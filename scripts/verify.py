"""Run with Python 3.9+. Exact polynomial checks for Notebook II, VII.21."""
from fractions import Fraction as Q
from math import factorial as fac, comb

def stages(n,p,d):
    # P_0=p. P_{s+1}=x dP_s/dx=p(1-p) dP_s/dp.
    coeff=[0,1]
    h=[Q(1)]+[Q(0)]*d
    for r in range(2,d+1):
        new=[0]*(len(coeff)+1)
        for i,v in enumerate(coeff):
            new[i]+=i*v
            new[i+1]-=i*v
        coeff=new
        c=n*sum(v*p**i for i,v in enumerate(coeff))/fac(r)
        h=[sum(h[m-r*j]*c**j/fac(j) for j in range(m//r+1)) for m in range(d+1)]
    return h

count=0
for n in [1,2,5,10]:
    for p in [Q(1,5),Q(1,3),Q(2,5)]:
        u=n*p
        w=[comb(n,k)*p**k*(1-p)**(n-k) for k in range(n+1)]
        h=stages(n,p,12)
        for d in range(13):
            assert h[d]*fac(d)==sum(v*(k-u)**d for k,v in enumerate(w))
            lhs=sum(h[j]*fac(d)*u**(d-j)/fac(d-j) for j in range(d+1))
            assert lhs==sum(v*k**d for k,v in enumerate(w))
            count+=1
assert sum(Q(w,27*(1+4*(k-1)**2)) for k,w in enumerate([8,12,6,1]))==Q(421,765)
assert stages(3,Q(1,3),2)[2]==Q(1,3)
print(count,"monomials and centered moments verified, plus both examples.")
