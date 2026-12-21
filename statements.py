"""Reproduce the selected Lean statements in STATEMENTS.md from the local sources."""
from pathlib import Path
import re
import sys

home = Path(__file__).resolve().parent
output = home/'STATEMENTS.md'
parts = []

def show(title, prose, *sources):
    parts.extend(['## '+title,prose.strip()])
    for name, keys in sources:
        rel = 'formal/Incidence/'+name+'.lean'
        body = (home/rel).read_text(encoding='utf-8')
        declarations = []
        for key in keys.split():
            hits = list(re.finditer(r'(?m)^(?:theorem|def|abbrev|structure) '+re.escape(key)+r'(?= |$)',body))
            if len(hits)!=1:
                raise ValueError((name,key))
            s = body[hits[0].start():]
            stop = s.index('\n\n')
            if s.startswith('theorem '):
                stop = s.index(' := by',0,stop)
            elif not s.startswith('structure '):
                m = re.search(r'\n\S',s[:stop])
                if m:
                    stop = m.start()
            if key not in s[:stop] or len(s[:stop].splitlines()[0]) < len(key)+3:
                raise ValueError((name,key,'truncated'))
            declarations.append(s[:stop].rstrip())
        parts.extend(['['+name+'.lean]('+rel+')','```lean\n'+'\n\n'.join(declarations)+'\n```'])

def document():
    parts.clear()
    parts.extend(['# Main statements in Lean',
        'These excerpts reproduce declarations from the linked source files up to the start of the proofs. Local variables, namespaces and imports are supplied by their modules. The excerpts are for comparison with the paper. Run `python3 -IB statements.py` to compare them with the distributed Lean sources. For the actual proof check see [the build instructions](README.md) and [the replay log](replay/lean.log).'])
    show('The family and its maximum',
        'In `Incidence.Arrays`, the parameter `k` counts the squares and corresponds to the paper’s `r`. The square definition includes a maximality field that enforces distinct complex rays. The tensor products give an orthonormal basis for each distinct pair. The conclusion of `family_bound` is uniform in the ambient space and family once the coefficient `l` is fixed. The maximum uses the standard complex coordinate space and includes zero.',
        ('Coordinates','Cell Square Orthogonal Family parameter'),
        ('Families','parameter_diverges family_bound'),
        ('Inversion','attainable maximumSize maximum_bound'))
    show('Finite sets and dimensions',
        'In `Incidence`, `r` is the real-valued dimension, `d` is its natural-number version and `size` is the cardinality as a real number. The logarithm `logp` has base `p`.',
        ('Closure','Space d r'),('Count','size'),('Rays','inside'),('Tensor','sp'),('Units','logp'))
    show('Hypotheses for the geometric bound',
        'Take one nonzero vector per ray. The zero subspace automatically satisfies `Mass`. Each subset with more than one representative spans at least two dimensions. A linear functional on that span extends to the ambient space, so `Hyperplanes` expresses the cut in the paper. The sparsity parameter in `SparseSpan` is twice the coefficient of the codimension threshold.',
        ('Mass','Mass'),('Incidences','Hyperplanes'),('Restriction','SparseSpan'))
    show('Orthogonality and its asymptotic estimate',
        'The left set `X` corresponds to `A`. Only this set needs cuts and sparsity. The uniform statement uses a lower bound only on the size of the right set. In `geometric_limit`, `L` is a filter, for instance the limit along a sequence. Both spaces and sets may vary. Finite sets in a larger space can be restricted to their joint span.',
        ('Hermitian','perpendicular orthogonal_incidence'),('Asymptotic','geometric_limit'))
    show('The midpoint estimate in Section 3',
        'Here `overlap` is the trace of the product of two orthogonal projectors. For this application the proof in `Incidence.Groups` evaluates traces on the available tight frame. In `Tight.joint` the term `r Q - r (Q ⊓ Pᗮ)` is the rank of the pairing. See also [the second cost](formal/Incidence/Outside.lean) and [the aggregate estimate](formal/Incidence/Aggregate.lean).',
        ('Frame','proj'),('Tight','Tight'),('Overlap','axis weight overlap'),('Midpoint','Tight.joint'))
    return '\n\n'.join(parts)+'\n'

if __name__ == '__main__':
    text = document()
    if sys.argv[1:] == ['--print']:
        print(text,end='')
    elif sys.argv[1:] or output.read_text(encoding='utf-8') != text:
        raise ValueError('Expected an exact match to STATEMENTS.md')
    else:
        print('PASS selected Lean definitions and theorem statements agree with the source files')

