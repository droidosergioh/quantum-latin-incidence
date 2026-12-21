"""Independent exact tests for the three projections and the two costs.

We use rational realifications of complex orthogonal projections.
The two tests of omitted terms at the end use scalar data only.
"""
from fractions import Fraction as F
from itertools import product

def need(ok,what):
    if not ok:
        raise ArithmeticError(what)

def rank(matrix):
    rows = [list(row) for row in matrix]
    n = len(rows)
    step = 0
    for col in range(n):
        pos = next((i for i in range(step,n) if rows[i][col]),None)
        if pos is None:
            continue
        rows[pos],rows[step] = rows[step],rows[pos]
        x = rows[step]
        for i in range(step+1,n):
            if rows[i][col]:
                a = rows[i][col]/x[col]
                rows[i] = [z-a*w for z,w in zip(rows[i],x)]
        step += 1
    need(step%2==0,'complex subspace')
    return step//2

def mul(A,B):
    cols = list(zip(*B))
    return tuple(tuple(sum(u*v for u,v in zip(x,y)) for y in cols) for x in A)

def tr(A):
    return sum(row[i] for i,row in enumerate(A))/2

def projections(n):
    # A nonzero v=x+iy gives two perpendicular real columns (x,y) and (-y,x).
    I = tuple(tuple(F(i==j) for j in range(2*n)) for i in range(2*n))
    Z = tuple(tuple(F(0) for _ in row) for row in I)
    out = {I,Z}
    for v in product((0,1,-1,2),repeat=n):
        if not any(v) or next(x for x in v if x)!=1:
            continue
        for a in range(min(n,2)):
            y = tuple(int(j==0)*a for j in range(n))
            x = tuple(v)+y
            z = tuple(-s for s in y)+tuple(v)
            d = sum(t*t for t in x)
            P = tuple(tuple(F(x[i]*x[j]+z[i]*z[j],d) for j in range(2*n))
                      for i in range(2*n))
            out.add(P)
            out.add(tuple(tuple(u-v for u,v in zip(r,s)) for r,s in zip(I,P)))
    return sorted(out)

def matrices():
    total,equal,skew,strict = 0,0,0,0
    for n in (2,3):
        data = projections(n)
        ids = range(len(data))
        d = list(map(rank,data))
        h,m = {},{}
        for i in ids:
            A = data[i]
            need(tr(A)==d[i] and mul(A,A)==A and tuple(zip(*A))==A,'projection')
        for i,j in product(ids,repeat=2):
            A = mul(data[i],data[j])
            h[i,j],m[i,j] = tr(A),rank(A)
            need(0 <= h[i,j] <= m[i,j] <= min(d[i],d[j]),'pairing rank')
            skew += h[i,j] < m[i,j]
        for i,j in product(ids,repeat=2):
            need((h[i,j],m[i,j])==(h[j,i],m[j,i]),'exchange symmetry')
            for u in ids:
                mid = h[u,i]+h[u,j]-d[u]
                need(2*mid <= m[i,j]+h[i,j],'midpoint')
                need(m[i,j]-h[i,j] <= 2*(m[i,j]-mid),'defect')
                total += 1
                equal += (2*mid == m[i,j]+h[i,j] and m[i,j] > 0)
                strict += (mid > h[i,j])
    need(min(skew,equal,strict)>0,'nontrivial tests')
    print('PASS',total,'complex projection triples including',equal,'nonzero rank equalities')
    print('PASS',skew,'pairs with trace below rank and',strict,
          'counterexamples to replacing the rank by the trace')

def costs():
    # Normalise sigma_0 to one. Test break points explicitly, then a grid.
    delta,L,H,K = F(1,8),F(17,15),F(4,15),F(229,72)
    need(H==(1+L)*delta and K==2+F(25,24)*L,'constants')
    need(F(25,24)*L/8 < F(1,5) and F(17,10) < 2-2*H*H,'negative coefficients')
    count,save,full,changed = 0,0,0,0
    for k in sorted({1+F(i,120) for i in range(361)}):
        for h in sorted({F(i,120) for i in range(161)} | {delta,k-H,k,H+1,(L+F(1,2))/4}):
            if h<0 or h>k or h>1+H:
                continue
            q = min(H,k-h)
            f = min(L,max(0,L+F(1,2)-4*h))
            rhs = 1-h/k+H*min(2*H,k-1)
            need(q+F(25,48)*f <= rhs,'pointwise saving')
            changed += q+F(3,5)*f > rhs
            save += f > 0
            full += f == L
            count += 1
    need(0<full<save<count and changed>0,'truncation tests')
    print('PASS',count,'pointwise trials including',save,'positive savings,',
          changed,'violations with the larger coefficient 3/5')

    # If Delta > delta, let x=X_t, y=Y_s, r=R_t. Check the crossed
    # estimate directly throughout both branches at r = 1/8.
    cases,active = 0,0
    grid = [F(i,64) for i in range(65)]
    for j in range(1,18):
        a = delta + (H-delta)*F(j,18)
        t = (H-a)/delta
        lower = min(L,max(0,L+F(1,2)-4*(2*a-delta)))
        need(0 < t == lower < L,'saving at worst overlap')
        for r in grid:
            for x in [F(i,32) for i in range(12)]:
                # The least y allowed by the relaxed scalar constraints.
                y = max(F(0),delta-(1+x)*r)
                need(y+r+x/8 >= delta and L*y+lower*r+L*x/8 >= H-a,'crossed charge')
                active += L*y+L*x/8 < H-a
                cases += 1
    need(0 < active < cases,'saving is sometimes needed')
    print('PASS',cases,'crossed estimates,',active,'fail without the outside saving')
    # A scalar case with A0 = Delta = 1/6 and R_s = R_t = 1/6.
    # This tests the extraction inequalities only, without a family assertion.
    a = F(1,6)
    need(delta < a < H <= a+L/6,'second cost cannot be dropped from this scalar proof')
    need(H <= a + ((H-a)/delta)/6,'saving at the worst overlap')

if __name__ == '__main__':
    matrices()
    costs()

