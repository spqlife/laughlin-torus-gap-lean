"""Full regularized Cholesky test on the M=32,n=5,k=11 momentum block.
Needs numpy/scipy/mpmath and roughly 5 GiB free RAM. No truncation by entry size.
BLAS roundoff is not enclosed. Passing is not a proof of semidefiniteness.
"""
import numpy as np
from scipy.linalg.blas import dsyrk
from scipy.linalg.lapack import dpotrf
from scipy.sparse import vstack
from contact_stress import B,sectors,check
M,n,k=32,5,11
b,rows=B(M,n,k)
H=b.T@b
# The rows of D are the two successive pair removals. Empty rows are harmless.
def twice(s):
    j=(k-s)%M
    c,_=B(M,3,j)
    return c@b[[rows[(w,s)] for w in sectors(M,3)[j]]]
D=vstack([twice(s) for s in range(2*M)],format='csr')
print('H',H.shape,'D',D.shape,'nonzeros',H.nnz,D.nnz,flush=True)
h=H.toarray(order='F')
L=dsyrk(1.,h,trans=1,lower=1)
L=dsyrk(-.00746,D.toarray(order='F'),trans=1,lower=1,beta=1.,c=L,overwrite_c=1)
L-=.1905*h
del h
d=1.e-10
L.ravel(order='F')[::L.shape[0]+1]+=d
# Independently check a subset of entries of the lower triangle before factoring.
rng=np.random.default_rng(14863)
idx=list(range(0,L.shape[0],397))
err=0.
for j in idx:
    for i in (j,int(rng.integers(j,L.shape[0]))):
        ref=float((H[:,i].T@H[:,j])[0,0]-.1905*H[i,j]-.00746*(D[:,i].T@D[:,j])[0,0]+d*(i==j))
        err=max(err,abs(ref-L[i,j]))
print('entry discrepancy',err,flush=True)
check(err<1.e-11,'assembly')
chol,info=dpotrf(L,lower=True,overwrite_a=True,clean=False)
print('regularizer',d,'dpotrf info',info,'minimum Cholesky diagonal',float(min(chol.diagonal())))
check(info==0 and np.isfinite(chol.diagonal()).all(),'regularized Cholesky')
print('PASS (floating point only).')
