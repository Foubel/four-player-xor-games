"""Exact finite check of the four-laboratory comparison in Section 8.
Derive a local decomposition of q/2 modulo one, using Z/4-valued lifts.
The asymptotic comparison in the article follows from Diao, Theorem 1.
"""
import itertools as it
import json

def partitions(n, k):
    if n == k == 0:
        yield ()
    if not n or not k or k > n:
        return
    for p in partitions(n-1,k-1):
        yield p+((n-1,),)
    for p in partitions(n-1,k):
        for j,c in enumerate(p):
            yield p[:j]+(c+(n-1,),)+p[j+1:]

def grouping(N):
    n=len(N)
    names=range(6*n)
    z=[set() for _ in names]
    target=set()
    for i,j in [(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5)]:
        for a,b in it.product(range(n),repeat=2):
            bit=(N[a]>>b)&1 if (i,j)==(2,5) else int(a==b)
            if bit:
                x,y=i*n+a,j*n+b
                z[x].add(y)
                z[y].add(x)
                target.add((x,y))
    # A local variable is a column-wise linear form in the 6n independent x bits.
    forms=[{x} for x in names]+z
    groups=[list(range(i*n,(i+1)*n))+list(range((6+i)*n,(7+i)*n)) for i in range(6)]
    def polar(a,b):
        # For a=b use the lift y_a/4. Its polar form has rank one,
        # including its diagonal. For a!=b use y_a y_b / 2.
        m=set()
        for x in forms[a]:
            for y in forms[b]:
                if a==b:
                    if x<=y:
                        m.add((x,y))
                elif x!=y:
                    m.symmetric_difference_update({(min(x,y),max(x,y))})
        return m
    def trial(L,diag):
        piv={}
        def reduce(v,sol):
            while v and (idx:=max(v)) in piv:
                V,B=piv[idx]
                v^=V
                sol^=B
            return v,sol
        for coalition in L:
            coords=[a for i in coalition for a in groups[i]]
            for a,b in it.combinations_with_replacement(coords,2):
                if a==b and not diag:
                    continue
                v,B=reduce(polar(a,b),{(a,b)})
                if v:
                    piv[max(v)]=v,B
        v,B=reduce(set(target),set())
        if v:
            return False
        # Independently recompute the full 6n-by-6n polar form, with both triangles.
        for x,y in it.product(names,repeat=2):
            v=0
            for a,b in B:
                v^=(x in forms[a]) and (y in forms[b])
                if a!=b:
                    v^=(x in forms[b]) and (y in forms[a])
            if v!=int((min(x,y),max(x,y)) in target):
                raise ValueError('Polar form mismatch')
        # The difference now has zero polar form and vanishes at zero.
        # It is an additive character, hence a product of local characters
        # since every x bit itself is observed by one group.
        return True
    P=list(partitions(6,4))
    if len(set(P))!=65:
        raise ValueError('Incomplete partition list')
    a=sum(trial(p,True) for p in P)
    b=sum(trial(p,False) for p in P)
    if a!=65:
        raise ValueError('Local splitting failed')
    return dict(n=n,rows_N=N,partitions=len(P),Z4_solutions=a,F2_quadratic_solutions=b)

if __name__=='__main__':
    print(json.dumps([grouping(N) for N in [[2,3],[2,4,3]]],indent=2))
