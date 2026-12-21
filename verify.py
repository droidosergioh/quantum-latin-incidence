"""Exact finite checks of the array and entropy arguments. Standard library only."""
import runpy
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
from pathlib import Path

def check(ok, context):
    if not ok:
        raise ArithmeticError(context)

def ray(x):
    first = next((t for t in x if t), 0)
    if not first:
        return ()
    g = gcd(*x) * (1 if first > 0 else -1)
    return tuple(t // g for t in x)

def project(x, mask):
    return ray(tuple(t for j,t in enumerate(x) if not (mask >> j) & 1))

def power(parts):
    # N times the entropy is the log of N^N divided by this integer.
    return prod(a**a for a in parts)

def running(dataset):
    xs = list(dataset)
    weights = [dataset[x] for x in xs]
    n = sum(weights)
    d = len(xs[0])
    all_masks = range(1 << d)
    labels = [[project(x,m) for x in xs] for m in all_masks]
    def counts(m, keep):
        c = Counter()
        for i in keep:
            c[labels[m][i]] += weights[i]
        return c
    cs = [counts(m,range(len(xs))) for m in all_masks]
    den = [power(c.values()) for c in cs]
    sub = chain = full_chain = exceptions = 0
    for m in all_masks:
        for t in all_masks:
            a = den[m] * den[t]
            b = den[m & t] * den[m | t]
            if a > b:
                exceptions += 1
            check(a <= b * n**cs[m | t][()], ('submodularity', m, t))
            sub += 1
            if (m & t) or not t:
                continue
            # Chain on the original law, charging the final exceptional set.
            r = t.bit_count()
            losses = [den[m | (1 << j)] for j in range(d) if (t >> j) & 1]
            check(prod(losses) <= den[m|t] * den[m]**(r-1) * n**(r*cs[m|t][()]),
                  ('full directional chain',m,t))
            full_chain += 1
            # Normalize outside the span of all chosen coordinate directions.
            keep = [i for i in range(len(xs)) if labels[m | t][i]]
            if not keep:
                continue
            k = sum(weights[i] for i in keep)
            y = power(counts(m, keep).values())
            losses = [power(counts(m | (1 << j), keep).values())
                      for j in range(d) if (t >> j) & 1]
            check(prod(losses) <= k**k * y**(len(losses)-1),
                  ('directional chain',m,t))
            chain += 1
    return sub,chain,full_chain,exceptions

def wedge(x, y):
    if not x or not y:
        return ()
    return ray(tuple(x[i]*y[j]-x[j]*y[i]
                     for j in range(len(x)) for i in range(j)))

def quadratic(x):
    return tuple(x[i]*x[j] for j in range(len(x)) for i in range(j+1))

def insert(echelon, v):
    # Fraction-free elimination over Q. All entries are rational, so
    # complex rank equals rational rank for these test configurations.
    for j,u in echelon:
        if v[j]:
            v = ray(tuple(a*u[j]-b*v[j] for a,b in zip(v,u)))
            if not v:
                return echelon
    j = next(i for i,a in enumerate(v) if a)
    return echelon + ((j,v),)

def spread_bound(rows):
    # Enumerate ALL nonempty subsets of the support. Work with
    # unnormalised integer weights, so this is lambda times total weight.
    best = F()
    def descend(i, basis, mass):
        nonlocal best
        if i == len(rows):
            if basis:
                best = max(best, F(mass,len(basis)))
            return
        x,w = rows[i]
        descend(i+1, basis, mass)
        descend(i+1, insert(basis, quadratic(x)), mass+w)
    descend(0, (), 0)
    return best

def lines_and_flags(weights, check_global):
    # In each nonzero quotient, use the Pluecker coordinates of a
    # line. The symbol () is the zero image, including a collapsed line.
    pts = sorted((x for x in weights if x),key=lambda x:(weights[x],x))
    w = weights
    s0 = sum(w[x] for x in pts)
    n = sum(w.values())
    if len(pts)<2:
        return [0]*5
    lines = {}
    for j,y in enumerate(pts):
        for x in pts[:j]:
            l = wedge(x,y)
            check(l and l == wedge(y,x), 'line coordinate')
            lines.setdefault(l,set()).update([x,y])
    bound = spread_bound([(x,w[x]) for x in pts]) if check_global else None
    if check_global:
        check(bound >= max(w[x] for x in pts), 'spread singleton')
    for l,row in lines.items():
        basis = ()
        for x in row:
            basis = insert(basis, quadratic(x))
        check(len(basis) == min(len(row),3), 'quadratic rank on line')
    num = [len(lines),0,0,0,0]
    for k in sorted({1,len(pts)//3,len(pts)//2,len(pts)-1}):
        if not k:
            continue
        I,J = pts[:k],pts[k:]
        marks = {}
        predicted = 0
        for l,row in lines.items():
            ordered = [v for v in J if v in row]
            marks[l] = set(ordered[-2:])
            unmarked = ordered[:-2]
            s = sum(w[x] for x in I if x in row)
            t = sum(w[x] for x in unmarked)
            predicted += s*t
            if t:
                h = w[unmarked[-1]]
                W = sum(min(w[x],h) for x in row)
                check(W == s+t+2*h, 'local cap')
                r = t-h
                gap = W*W-3*h*W-3*s*t
                check(0 <= gap == s*s-s*r+r*r+3*h*r, 'two marks')
                num[1] += 1
        if check_global:
            check(predicted <= bound*s0, ('global line sum',predicted,bound,s0))
            num[2] += 1
        observed = 0
        def denom(xs,pivot):
            mass = Counter()
            for v in xs:
                mass[wedge(pivot,v)] += w[v]
            return power(mass.values())
        for u in I:
            good = {}
            bad = 0
            for v in J:
                l = wedge(u,v)
                if v not in marks[l]:
                    bad += w[v]
                else:
                    good.setdefault(l,set()).add(v)
            observed += w[u]*bad
            if w.get((),0):
                good.setdefault((),set()).add(())
            check(all(len(t)<=3 for t in good.values()), 'three labels')
            # Exponentiate both sides of the two-flag inequality.
            full = denom(w,u)*power(w[x] for x in I)
            split = denom(I,u)*power(w.values())*12**n*n**bad
            check(full <= split, ('two flags',u,k))
            num[3] += 1
        check(observed == predicted, 'sum of missed pairs')
        num[4] += observed > 0
    return num

def weighted():
    # One mark does not prove the local off-diagonal inequality.
    # Three distinct squares on a line are linearly independent and
    # may be mapped to an orthonormal triple. Give all three weight 1.
    # With one light and two heavy points this has s=1 and t=1 if
    # only one heavy point is marked. All distinct-pair overlaps vanish.
    xs = [(1,0),(0,1),(1,1)]
    b = ()
    for x in xs:
        b = insert(b,quadratic(x))
    # The invertible map (a,b,c) -> (a-b,c-b,b) implements this
    # change of coordinates on the triples (x^2, xy, y^2).
    imgs = [(a-b0,c-b0,b0) for a,b0,c in map(quadratic,xs)]
    norms = [sum(z*z for z in v) for v in imgs]
    off = sum(sum(a*b0 for a,b0 in zip(u,v))**2
              for i,u in enumerate(imgs) for j,v in enumerate(imgs) if i!=j)
    s = len(xs[:1])
    t = len(xs[1:])-1
    check(len(b)==3 and norms==[1,1,1] and off < s*t, 'one-mark control')
    print('PASS negative control for the one-mark local inequality')
    tally = [0]*5
    for d in (2,3,4):
        pts = sorted({ray(x) for x in product(range(-1,2),repeat=d)}-{()})
        for case in range(4):
            w = {x:(1 if case == 0 else
                    1 + ((i*i+2*i+case)%7 if case<3 else 3**(i%8)))
                 for i,x in enumerate(pts)}
            if case:
                w[()] = 3*case
            for i,z in enumerate(lines_and_flags(w,d<=3)):
                tally[i] += z
    check(min(tally) > 0, 'coverage')
    print('PASS line ranks, local caps, full subset spread tests, flag bounds, nonzero misses',
          *tally)


def checks():
    for script in ('finite_square.py','outside.py','projections.py','statements.py'):
        runpy.run_path(str(Path(__file__).with_name(script)), run_name="__main__")

    # Projective submodularity fails without the exception on the sum.
    # Both points coalesce modulo either axis, and are distinct modulo 0.
    bad = {(1,1):1,(1,2):1}
    check(running(bad)[3] > 0, 'unconditional submodularity should fail')
    print('PASS negative control for dropping the exceptional set')
    totals = [0]*4
    for d in (3,4,5,6):
        xs = sorted({ray(x) for x in product(range(-1,2),repeat=d)} - {()})
        for case in range(3):
            # Two invertible triangular changes of coordinates, and the original system.
            mat = [[int(i == j) if i >= j else
                    (0 if not case else (i+2*j+case)%5-2)
                    for j in range(d)] for i in range(d)]
            data = {}
            for i,x in enumerate(xs):
                y = ray(tuple(sum(a*b for a,b in zip(row,x)) for row in mat))
                data[y] = 1 if case == 0 else 1 + (i*i + 2*i + case) % 7
            check(len(xs) == len(data), 'change of coordinates')
            for j,u in enumerate(running(data)):
                totals[j] += u
    print('PASS integer entropy checks for 12 projective configurations')
    print('  submodularity with the exception term',totals[0])
    print('  independent-direction chain inequalities',totals[1])
    print('  unconditioned directional chains',totals[2])
    print('  failures without the exception term',totals[3])
    check(totals[3] > 0, 'exceptional set was not tested')

    weighted()

    # Exact constants and every step of 1,650 quadratic schedules.
    C,a = F(8,3),F(10,7)
    def ramp(q,T,t):
        if t<T:
            x=max(0,t+2*q-T)
            return F(2*x*x,9*q),F(4*x,9*q)
        return F(8,9)*q + a*(t-T),a
    check(5*a+F(8,9)-8 == F(2,63), 'chain margin')
    check(3-(C-1)-F(8,9)-(a-1) == F(1,63), 'list margin')
    total = 0
    for q in range(1,151):
        for i in range(11):
            T = 2*q + (2*q*i)//10
            D = T+5*q
            check(not ramp(q,T,0)[0], 'initial allowance')
            for t in range(T+q):
                f,v = ramp(q,T,t)
                rate = (C+v)/2
                check(0<=v<=a and 1<rate<C, 'slopes')
                check(ramp(q,T,t+1)[0] >= f+v, 'step')
                check(f + rate*(D-q-t) >= 8*q, 'closure room')
                check(C+v == 2*rate and 2*C+v >= 3*rate, 'increment')
                if t>=T:
                    check(a*(D-t)+f == 8*q+F(2,63)*q, 'chain')
                    check(8*q-D+t-(C-1)*q-f >= F(1,63)*q, 'list')
                total += 1
    print('PASS 1650 quadratic schedules covering',total,'individual steps')
    # Negative controls for using zero loss before T or lowering the late rate.
    q,T = 9,27
    check(C/2*(T+4*q-(T-1)) < 8*q, 'quadratic cost is needed for this room bound')
    check(5*F(7,5)+F(8,9)<8, 'reduced late slope should fail')
    print('PASS two altered schedules violate their required margins')

    endpoint = F(1145,1241)
    coeff = F(229,72)
    for j in range(1,151):
        gamma = endpoint+(1-endpoint)/(j+1)
        sigma0 = (endpoint+gamma)/2
        delta = sigma0/8
        H = 4*sigma0/15
        hstar = (coeff*(1-sigma0)+H)/2
        tau = (hstar-coeff*(1-sigma0))/2
        tol = tau/128
        check(coeff*(1-sigma0)+tau<hstar<H and 8*delta<gamma,'extraction')
        check((coeff+tau)*(1+tol) < (1-tol)**2*((hstar+(coeff+2)*sigma0)*(1-tol)-2*sigma0),
              'strict averaging margin')
        rho = gamma/8
        eta = (rho-delta)/10000
        M = gamma+delta+eta+1
        sigma = eta/M
        for i in range(11):
            p = (5/eta).__ceil__()+i
            D = p*(gamma-2*eta+(delta+2*eta)*F(i,10))
            D = D.__ceil__() if i==0 else D.__floor__()
            K = ((gamma+delta)*p-D).__floor__()
            check((gamma-2*eta)*p<=D<=D+K<=(gamma+delta)*p,'dimension')
            q = (rho*p).__floor__()
            T = D-5*q
            m = (20*eta*p).__floor__()
            w = (delta+10*eta)*p
            check(1<=q and w<q and T>=2*q and 10*eta*p<=m, 'rounded lengths')
            check(4*eta*p<=q and D+2*eta*p<=9*q, 'rounded room')
            check((gamma+2*eta)*p < F(8,9)*q+a*(D-T-eta*p), 'rounded chain')
            check(D+eta*p+2+sigma*(T+q)+(F(8,9)+a-1)*q+(C-1)*w <=
                  (gamma-2*eta)*p+T, 'rounded deficit')
            check(D-q+m+6+eta*p<=(gamma-2*eta)*p, 'rounded rank')
            check(D+K+2-w+eta*p/4 <= (gamma-2*eta)*p, 'rounded counts')
    check(coeff*(1-endpoint) == 4*endpoint/15, 'endpoint')
    print('PASS 1650 rounded asymptotic tests and equality at 1145/1241')


    # Check that all public theorems written in the archive are inspected.
    root = Path(__file__).resolve().parent
    runpy.run_path(str(root/'formal/inventory.py'),run_name="__main__")
    check((root/'upper.tex').read_text().count('1145/1241') >= 6, 'manuscript endpoint')
    print('This finite stress test does not certify the asymptotic proof.')

if __name__ == '__main__':
    checks()

