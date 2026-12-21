"""Independent exact tests for the finite identities in Sections 2 and 3.

The order-nine example tests actual marginals and the variance calculation.
The chosen small groups test these identities only. The asymptotic size,
codimension and slack conditions are outside the scope of these examples. In these cases the crossed estimate holds
without the saving. The separate order-28 example needs that term.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

def require(test, label):
    if not test:
        raise ArithmeticError(label)

def rank(rows):
    echelon = {}
    for v in rows:
        row = list(map(F, v))
        for j in range(len(row)):
            a = row[j]
            if not a:
                continue
            if j not in echelon:
                echelon[j] = [t/a for t in row]
                break
            row = [x-a*y for x,y in zip(row,echelon[j])]
    return len(echelon)

n, r = 9, 1
p, d = F(n-1,r), r+1
N = n*n
cells = range(N)

def gram():
    # Coordinates are third roots of unity divided by 3. Use i+j on
    # non-axis frequencies and i-j elsewhere in the affine plane over F_3.
    plane = list(product(range(3),repeat=2))
    def vector(i,j):
        return tuple(sum(t*(x+y if a*b else x-y)
                     for t,x,y in zip((a,b),i,j))%3 for a,b in plane)
    X = [vector(i,j) for i in plane for j in plane]
    def scalar(x,y):
        c = Counter((b-a)%3 for a,b in zip(x,y))
        # omega^2 = -1-omega. The answer is real for these phases.
        require(c[1] == c[2] and (c[0]-c[1])%3 == 0, 'cyclotomic scalar')
        return (c[0]-c[1])//3
    return [[scalar(x,y) for y in X] for x in X]  # 3 times the Gram matrix

def square():
    A = gram()
    P = [[x*x for x in row] for row in A]         # 9 times projector Gram
    D = rank(P)
    require(rank(A) == n and D == 33 and n <= D <= (n-1)**2+r, 'ranks')
    weight = [[int(s//n == t//n)+int(s%n == t%n) for t in cells] for s in cells]
    line = range(n)
    for s in cells:
        for t in cells:
            a = weight[s][t]
            if s == t:
                require(A[s][t] == 3 and a == d, 'diagonal')
            else:
                require(abs(A[s][t]) < 3 and a <= 1, 'distinct rays')
                require(a*A[s][t] == 0, 'row or column orthogonality')
        # Test each matrix entry in the basis on row zero.
        for i,j in product(line,repeat=2):
            c = sum(w*A[i][t]*A[t][j] for t,w in enumerate(weight[s]))
            require(c == d*9*(i == j), 'mixed contraction')
    for i,j in product(line,repeat=2):
        require(sum(A[i][t]*A[t][j] for t in cells) == n*9*(i == j), 'tight frame')
    degree = sum(bool(x) for row in A for x in row)
    require(0 < degree <= n**3*p, 'ordered pairs')
    print('PASS n=9 with 81 distinct rays, projector rank',D,
          'and',N*n*n,'matrix entries of mixed contractions')
    return P,weight

def compression(P):
    # All the nonempty coordinate subspaces from the nine row bases.
    # Include every ray lying in a tested space, even from other rows.
    trials,beyond = 0,0
    perp = [sum(1 << t for t,v in enumerate(row) if v == 0) for row in P]
    for i,mask in product(range(n),range(1,1<<n)):
        basis = [i*n+j for j in range(n) if (mask>>j)&1]
        j = len(basis)
        w = [sum(P[s][t] for s in basis) for t in cells]
        contained = sum(1 << t for t,x in enumerate(w) if x == 9)
        count = contained.bit_count()
        beyond += int(count > j and j < n)
        require(j <= count <= j*p**(j-1) and sum(w) == 9*j*n, 'subspace mass')
        # Count only genuine hyperplanes with nonzero projected normal.
        c = [(x,(v&contained).bit_count()) for x,v in zip(w,perp) if x]
        require(sum(x*q for x,q in c) >= 9*d*(j-1)*count, 'compression')
        require(max(q for x,q in c)*j*p >= (j-1)*count, 'proper cut')
        trials += 1
    require(trials == 4599 and beyond > 0, 'compression coverage')
    print('PASS',trials,'coordinate subspace checks including',beyond,
          'proper subspaces with extra rays')

def grouping(P,weight,groups,sigma):
    delta = sigma/8
    cap, L, coeff = 4*sigma/15, F(17,15), F(229,72)
    A = gram()
    # For each group an initial segment is an orthonormal basis of its span.
    # Some groups are larger and some span the same space.
    J = range(len(groups))
    k = [rank([A[x] for x in U]) for U in groups]
    basis = [U[:j] for U,j in zip(groups,k)]
    b = [len(U) for U in groups]
    K = [j/p for j in k]
    require(min(K) >= sigma > 3*delta > 0 and sigma < 1, 'local parameters')
    where = {s:i for i,U in enumerate(groups) for s in U}
    G = list(where)
    require(len(set(b)) >= 2 and len(G) == sum(b) < N, 'partition')
    for B in basis:
        require(all(P[s][t] == 9*(s == t) for s,t in product(B,repeat=2)), 'basis')
    w = [[F(sum(P[s][t] for t in B),9) for s in cells] for B in basis]
    H = [[sum(w[i][t] for t in B) for B in basis] for i in J]
    mu = [[x/(n*k[i]) for x in w[i]] for i in J]
    for i in J:
        require(all(0 <= v <= 1 for v in w[i]) and sum(mu[i]) == 1, 'marginal')
        require(all(w[i][s] == 1 for s in groups[i]), 'span')
        for j in J:
            require(H[i][j] == H[j][i] and 0 <= H[i][j] <= min(k[i],k[j]), 'cross trace')
            require(bool(H[i][j]) == any(w[i][s] for s in groups[j]), 'enlargement')
    t = [sum(mu[where[u]][s] for u in G) for s in cells]
    require(sum(t) == len(G), 'covered-cell multiplicity')
    # Deliberately omit the group multiplicities.
    require(sum(sum(row) for row in mu) != len(G), 'unweighted control')
    V = sum((x-1)**2 for x in t)
    trace = sum(b[i]*b[j]*H[i][j]/(n*k[i]*k[j]) for i,j in product(J,repeat=2))
    require(V+2*len(G)-N == sum(x*x for x in t) <= trace, 'variance')
    X = [x-sigma for x in K]
    excess = sum(b[i]*X[i] for i in J)
    z = [min(2*cap,X[where[s]]) if s in where else F(0) for s in cells]
    require(sum(x*y for x,y in zip(t,z)) <= F(3,2)*excess+cap*V, 'clipped moment')

    positive,zero,broadened = 0,0,0
    omega, Y, q, fs, save, second, base = [],[],[],[],[],[],[]
    for i in J:
        visible = {s for s in cells if w[i][s]}
        region = visible.union(s for s in G if H[i][where[s]])
        broadened += len(region)-len(visible)
        g = len(region)/(n*p)
        require(g >= K[i], 'extent')
        omega.append(region)
        Y.append(g-sigma)
        e,charge,disc = [],[],[]
        for s in cells:
            if s in where:
                j = where[s]
                rho = H[i][j]/p
                loss = 1-rho/K[j]
                cost = min(cap,K[j]-rho)
            else:
                rho,loss,cost = F(0),F(1),cap
            cost = cost if X[i] <= cap else F(0)
            f = min(L*sigma,max(0,L*sigma+sigma/2-4*rho))
            require(0 <= cost <= sigma*loss+F(4,15)*z[s]-F(25,48)*f, 'truncation')
            e.append(loss)
            charge.append(cost)
            disc.append(f)
        def mean(v):
            return sum(a*y for a,y in zip(mu[i],v))
        corr = sum(b[j]*H[i][j]/(n*k[i]*k[j]) for j in J)
        require(mean(e) <= g/K[i]-corr, 'enlarged expectation')
        q.append(charge)
        fs.append(disc)
        save.append(mean(disc))
        second.append(min(2*L*delta,L*Y[i]+save[i]+L*X[i]/8))
        base.append(X[i]+2*mean(charge))

    Z = sum(b[i]*Y[i] for i in J)
    S = sum(b[i]*save[i] for i in J)
    first = sum(b[i]*base[i] for i in J)
    require(first <= 2*Z+2*sigma*(N-len(G))-excess/5
            -(2-2*F(4,15)**2)*sigma*V-F(25,24)*S, 'first charge')
    js = [second[where[s]] if s in where else F(0) for s in cells]
    extra = sum(u*v for u,v in zip(t,js))
    require(extra <= F(25,24)*(L*Z+S+L*excess/8)+F(17,10)*sigma*V, 'second charge')
    require(first+extra <= coeff*Z+2*sigma*(N-len(G)), 'aggregate')
    require(any(js), 'nonzero second charge')
    for i in J:
        C = base[i]+sum(u*v for u,v in zip(mu[i],js))
        left,right = [0]*N,[0]*N
        expectation,diagonal = 0,0
        for s,v in product(cells,repeat=2):
            prob = w[i][s]*w[i][v]*weight[s][v]/(n*d*k[i]**2)
            left[s] += prob
            right[v] += prob
            cost = X[i]+q[i][s]+q[i][v]+(js[s]+js[v])/2
            expectation += prob*cost
            if s == v:
                diagonal += prob
            elif prob:
                require(not P[s][v] and prob*n*d*k[i]**2 <= 1, 'sampled pair')
                positive += int(cost < cap)
            elif cost < cap and P[s][v]:
                zero += 1
        require(left == right == mu[i] and expectation == C, 'both marginals and cost')
        require(diagonal*k[i] <= 1, 'diagonal probability')

    # Use the actual cross-Gram rank between two bases, without
    # inferring that rank from the trace or the sampling law.
    active,needed = 0,0
    for j,l in product(J,repeat=2):
        m = rank([[A[x][y] for y in basis[l]] for x in basis[j]])
        joint = k[j]+k[l]-m
        gap = joint/p-sigma
        R = sum(mu[j][s] for s in cells if s not in omega[l])
        require(gap <= Y[l]+K[j]*R, 'outside mass')
        for i in J:
            mid = H[i][j]+H[i][l]-k[i]
            require(2*mid <= m+H[j][l], 'midpoint')
            a = X[i]+(k[j]+k[l]-H[i][j]-H[i][l])/p
            require((a-gap)*p == m-mid >= 0, 'dimension deficit')
            if a+(second[j]+second[l])/2 < cap:
                require(gap <= delta, 'cheap pair')
            if delta < gap and a < cap:
                active += 1
                needed += L*Y[l]+L*X[j]/8 < cap-a
                ratio = (cap-a)/delta
                require(0 < ratio < L and save[j] >= ratio*sigma*R, 'outside saving')
                require(L*Y[l]+save[j]+L*X[j]/8 >= cap-a, 'compensating cost')
            if X[i]+q[i][groups[j][0]]+q[i][groups[l][0]] < cap:
                require(H[i][j] > 0 and H[i][l] > 0 and
                        set(groups[j]) | set(groups[l]) <= omega[i], 'group inclusion')
    return positive,zero,broadened,active,needed

def main():
    P,weight = square()
    compression(P)
    # Mix unequal lengths, uncovered cells, repeated spans and redundant rays.
    cases = [
        ([[0,3,6],[1,2,4,5,7,8],range(9,15),range(18,25),range(27,45),
          range(45,54),range(54,58),range(58,63),range(63,71)],F(3,8)),
        ([range(1,9),[9,10,12,13,14,15,16,17],range(18,27),range(27,54),
          range(54,62),range(63,71),range(72,81)],F(49,50)),
        ([list(range(1,9))+[9,12,15],range(18,27),range(27,54),range(54,81)],F(999,1000))]
    results = [grouping(P,weight,*data) for data in cases]
    good,bad,more,active,needed = map(sum,zip(*results))
    require(min(good,bad,more,active) > 0 and needed==0, 'nontrivial cases')
    print('PASS',active,'crossed checks for actual groups,',needed,'need the saving')
    print('PASS unequal groups, variance, both costs, midpoint, outside mass and both marginals for',
          sum(len(groups) for groups,_ in cases),'groups')
    print('PASS',good,'positive-probability low-cost pairs and',bad,
          'nonorthogonal zero-probability controls across groups')
    print('PASS unweighted group counts rejected and',more,'enlargements by cell')

if __name__ == '__main__':
    main()

