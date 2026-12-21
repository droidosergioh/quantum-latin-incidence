"""Exercise the outside-mass estimate on a genuine square of order 28.

This is a finite test of the two costs only. With sigma_0 = 24/27 the
asymptotic parameter restrictions, coverage and mass hypotheses are not
imposed. Each of the two selected groups has dimension 24 and their
pairing has rank 20. Both orientations need a nonzero outside term.
"""
from fractions import Fraction as F
from itertools import product, combinations


def check(ok,reason):
    if not ok:
        raise ArithmeticError(reason)


def quaternion(x,y):
    a,b,c,d=x
    A,B,C,D=y
    return (a*A-b*B-c*C-d*D, a*B+b*A+c*D-d*C,
            a*C-b*D+c*A+d*B, a*D+b*C-c*B+d*A)


def scalar(x,y):
    return sum(a*b for a,b in zip(x,y))


def example():
    # A cell in block (i,j) uses one summand of C^28, indexed by i+j.
    # Within that four-space use the normalized real quaternion e_a r_i e_b.
    n=28
    e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
    block,vec={},{}
    for row,col in product(range(n),repeat=2):
        i,a=divmod(row,4)
        j,b=divmod(col,4)
        block[row,col]=(i+j)%7
        r=(1,2,3,4+i)
        v=quaternion(quaternion(e[a], r),e[b])
        check(scalar(v,v)==scalar(r,r)>0,'normalization')
        vec[row,col]=v
    # Compare every unordered pair by squared inner products before normalization.
    total=basis=0
    for s,t in combinations(block,2):
        a,b=vec[s],vec[t]
        dot=scalar(a,b) if block[s]==block[t] else 0
        check(dot*dot<scalar(a,a)*scalar(b,b),'repeated ray')
        total+=1
        if s[0]==t[0] or s[1]==t[1]:
            check(dot==0,'line')
            basis+=1
    check((total,basis)==(306936,21168),'pair counts')
    print('PASS 28 by 28 example,',total,'ray pairs and',basis,'row or column pairs')

    # Take the first 24 cells on rows zero and four. Each group consists of
    # six orthonormal block bases, so the projectors are diagonal by blocks.
    groups=[{(row,j) for j in range(24)} for row in (0,4)]
    spaces=[{block[v] for v in group} for group in groups]
    for g,V in zip(groups,spaces):
        check(len(V)==6 and all(sum(block[v]==b for v in g)==4 for b in V),'span')
    A,B=spaces
    k,m=4*len(A),4*len(A & B)
    check(k==24 and m==20 and k==4*len(B),'dimensions')
    p=F(n-1)
    sigma=k/p
    delta,L,H=sigma/8,F(17,15),4*sigma/15
    gap=(2*k-m)/p-sigma
    price=(k-m)/p
    check(delta<gap==price<H,'the first cost alone would accept')
    regions=[{s for s,j in block.items() if j in V} for V in spaces]
    omega=[R.union(*(g for g in groups if g & R)) for R in regions]
    covered=set().union(*groups)
    for i in (0,1):
        j=1-i
        R=regions[i]
        # w_i is exactly the indicator of R, so mu_i is uniform there.
        check(len(R)==n*k and len(omega[i])==n*k+4,'enlargement')
        outside=R-omega[j]
        rate=F(len(outside),len(R))
        check(rate==F(108,672),'outside probability')
        y=len(omega[j])/(n*p)-sigma
        check(L*y < H-price,'outside charge is necessary')
        def f(v):
            rho=F(0)
            if v in covered:
                rho=(k if v in groups[i] else m)/p
            return min(L*sigma,max(0,L*sigma+sigma/2-4*rho))
        saving=sum(map(f,R))/len(R)
        check(all(f(v)>=8*(H-price) for v in outside),'pointwise outside charge')
        check(saving>=8*(H-price)*rate,'outside contribution')
        check(L*y+8*(H-price)*rate>=H-price,'outside cells alone suffice')
        check(L*y+saving>=H-price,'crossed charge')
        # In this symmetric example X=0 and the two second costs coincide.
        J=min(2*L*delta,L*y+saving)
        check(price+J>=H,'full cost rejects the large gap')
        # Count actual positive sampling probabilities between these groups.
        pairs=[(s,t) for s in groups[i] for t in groups[j]
               if s in R and t in R and s[1]==t[1]]
        check(len(pairs)==20 and all(block[s]!=block[t] for s,t in pairs),'nonempty sampling')
    print('PASS both directions need the outside term, 20 possible sampled pairs each way')


if __name__ == '__main__':
    example()
