"""Non-certified numerical comparison of leading and refined saddle formulas."""
import numpy as np
import pandas as pd
from scipy.special import lambertw,gammaln
p=pd.read_csv('samples.csv'); n=p.n.to_numpy(); q=(p.k.to_numpy()-1)/n
s=lambertw(n,1)
C=-(2*s**4+9*s**3+16*s**2+6*s+2)/(24*(1+s)**3)
D=C+(q*q-q)*s*s/2+(q*s-q*q*s*s)/(2*(1+s))-q*s*(1+3*s+s*s)/(2*(1+s)**2)
z=n/s-n*np.log(s)-.5*np.log(2*np.pi*n*(1+s))-q*s
lead=-np.sin(z.imag); corrected=-np.imag(np.exp(1j*z.imag)*(1+D/n))
actual=p.sign.to_numpy()*np.exp(p.log_abs_scaled.to_numpy()-(np.log(4*np.pi)+gammaln(n+1)+z.real))
for a,b in [(100,300),(1000,2000),(4000,5000)]:
    m=(n>=a)&(n<=b)
    print(a,b,'samples',m.sum(),'leading max error',max(abs(lead[m]-actual[m])), 'corrected max error',max(abs(corrected[m]-actual[m])))
m=(p.k.to_numpy()==1)&(n>=100)&(n<=5000)
print('first-column mismatches; leading:',n[m&(np.sign(lead)!=p.sign.to_numpy())], 'corrected:',n[m&(np.sign(corrected)!=p.sign.to_numpy())])
