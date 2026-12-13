from math import factorial as f,sqrt
import numpy as np
print('DATA = [')
for t,X in enumerate(np.load('fix3663.npz').values()):
 I=[(p,j,p+j-t) for p in range(4) for j in range(7) if 0<=p+j-t<=6]
 u=[1]+[2.**(p-t)*f(p)*f(j)*f(i)/f(t) for p,j,i in I]
 X+=np.eye(len(u))*6e-9
 print('[')
 for a in range(len(u)):
  print(' [',','.join(str(round(X[a,b]*10**14/sqrt(u[a]*u[b]))) for b in range(a+1)),'],')
 print('],')
print(']')
