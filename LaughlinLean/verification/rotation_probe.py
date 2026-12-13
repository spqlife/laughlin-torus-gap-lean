"""Exact two-mode rotation tests. Columns use sqrt(2)*a and the single displacement.
A coefficient has form q * sqrt(2)^parity / sqrt(3)^T before normalization.
"""
from math import comb
from fractions import Fraction as Q

def numer(t,m,p,wrong=False):
    # [x^p y^(t-p)] (x - sqrt(2)y)^m (sqrt(2)x+y)^(t-m)
    total=0
    for i in range(max(0,p-(t-m)),min(p,m)+1):
        total+=comb(m,i)*comb(t-m,p-i)*((-1 if not wrong else 1)**(m-i))*2**((m+p-2*i)//2)
    return total

def entry(t,p,k,wrong=False):
    # Multiply two row entries and divide out common nonzero sqrt factors.
    return sum(Q(comb(t,m)*numer(t,m,p,wrong)*numer(t,m,k,wrong)*
            2**(((m+p)%2+(m+k)%2)//2),3**t) for m in range(t+1))

count=0
wrong=0
for t in range(10):
    for p in range(t+1):
        for k in range(t+1):
            ref=comb(t,p) if p==k else 0
            assert entry(t,p,k)==ref
            count+=1
            wrong+=entry(t,p,k,True)!=ref
    for m in range(t+1):
        # p=0 binomial law
        assert Q(numer(t,m,0)**2*2**(m%2)*comb(t,m),3**t)==Q(comb(t,m)*2**m,3**t)
assert wrong>0
print(f'Exact rotation rows T=0..9: {count} entries, {wrong} rejections with a wrong sign')
