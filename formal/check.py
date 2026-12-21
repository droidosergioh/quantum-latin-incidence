"""Rebuild, check the axiom lists and replay the proof in the kernel."""
import json, os, re, runpy, subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
os.chdir(here)
os.environ.setdefault('LEAN_NUM_THREADS','2')
def require(test,reason):
    if not test:
        raise ValueError(reason)
def run(*args,at=here,show=True):
    if show:
        print('$',' '.join(args),flush=True)
    p=subprocess.run(args,cwd=at,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if show or p.returncode:
        print(p.stdout,end='',flush=True)
    require(p.returncode==0,args)
    return p.stdout

manifest=Path('lake-manifest.json').read_bytes()
version=Path('lean-toolchain').read_text().strip().split(':v')[-1]
require('version '+version+',' in run('lean','--version'),'toolchain version')
log=run('lake','build','Incidence')
require(not re.search(r'\b(?:warning|error):',log),'build diagnostics')
require(manifest==Path('lake-manifest.json').read_bytes(),'dependency manifest changed')
data=json.loads(manifest)
for item in data['packages']:
    repo=here/data['packagesDir']/item['name']
    rev=run('git','rev-parse','HEAD',at=repo,show=False).strip()
    require(rev==item['rev'],item['name'])
    print(item['name'],rev)
audit=run('lake','env','lean','-DautoImplicit=false','-DwarningAsError=true','Inspect.lean')
expected=runpy.run_path(str(here/'inventory.py'))['inventory']()
actual=set()
for name,axioms in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",audit,re.M):
    require(set(axioms.split(', '))<={'Classical.choice','Quot.sound','propext'},name)
    actual.add(name)
actual.update(re.findall(r"^'([^']+)' does not depend on any axioms",audit,re.M))
require(expected==actual and {'Incidence.find_closure','Incidence.bound','Incidence.early_budget','Incidence.Timing.small','Incidence.projected_rank','Incidence.Balance.weighted_lines','Incidence.finite_incidence','Incidence.incidence_theorem','Incidence.orthogonal_incidence','Incidence.geometric_limit','Incidence.Support.marked_bound','Incidence.Support.eventual_charge','Incidence.Groups.Data.trace_lower','Incidence.saving_cost','Incidence.Groups.Tight.joint','Incidence.Groups.Data.crossed_charge','Incidence.Groups.Data.low_price','Incidence.Groups.Data.discount','Incidence.Groups.Data.supplement_bill','Incidence.threshold','Incidence.Groups.joint_dim','Incidence.Groups.Data.dimension_charge','Incidence.Groups.Data.overlap_gap','Incidence.Groups.Data.cost_total','Incidence.Groups.one_square','Incidence.Groups.Small.crude','Incidence.Arrays.Family.selected','Incidence.Arrays.family_bound','Incidence.Arrays.parameter_diverges','Incidence.Arrays.maximum_bound'}<=actual,expected-actual)
os.environ['LEAN_NUM_THREADS']='1'
replay=run('lake','env','leanchecker','--verbose','Incidence')
modules=set(re.findall(r'^replaying (\S+)',replay,re.M))
wanted={'Incidence'}|{'Incidence.'+p.stem for p in Path('Incidence').glob('*.lean')}
require(len(wanted)==90 and wanted<=modules,wanted-modules)
print('PASS Incidence',len(actual),'axiom reports,',len(wanted),'modules')
