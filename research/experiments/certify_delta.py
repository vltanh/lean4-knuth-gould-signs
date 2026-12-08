"""Exact rational enclosure of delta=e*E1(1) by fixed-point integers."""
from pathlib import Path

def ceildiv(a,b): return -((-a)//b)

def delta_interval(p=5000, M=4096, P=13000):
    assert M >= 2 and M & (M-1) == 0 and P > p
    S=1<<P
    # log(2)=2 sum_{j>=0} 1/((2j+1)*3**(2j+1)).
    lo=hi=0; j=0; pow3=3
    while True:
        d=(2*j+1)*pow3
        if d>S:
            hi+=ceildiv(18*S,8*d)
            break
        lo+=2*(S//d); hi+=2*ceildiv(S,d)
        j+=1; pow3*=9
    lo*=M.bit_length()-1; hi*=M.bit_length()-1
    # E1(1)=E1(M)+log(M)+sum (-1)^k (M**k-1)/(k*k!).
    tl=th=vl=vh=S
    K=4*M
    for k in range(1,K+1):
        tl=M*tl//k; th=ceildiv(M*th,k)
        vl=vl//k; vh=ceildiv(vh,k)
        al=(tl-vh)//k; ah=ceildiv(th-vl,k)
        if k%2: lo-=ah; hi-=al
        else: lo+=al; hi+=ah
    # Alternating tail after K is between minus its first term and zero.
    lo-=ceildiv(ceildiv(M*th,K+1),K+1)
    # 0<E1(M)< e**(-M)/M < (3/8)**M/M.
    hi+=ceildiv(S*pow(3,M),M*pow(8,M))
    assert 0<lo<=hi
    # e=sum 1/k!; bound positive tail by twice last term.
    el=eh=S; tl=th=S; k=0
    while th>1:
        k+=1; tl//=k; th=ceildiv(th,k)
        el+=tl; eh+=th
    eh+=2*th
    dl=lo*el//S; dh=ceildiv(hi*eh,S)
    scale=1<<(P-p)
    L=dl//scale; U=ceildiv(dh,scale)
    assert 0<L<U<(1<<p) and U-L<=2
    return 1<<p,L,U

if __name__=='__main__':
    D,L,U=delta_interval()
    Path(__file__).with_name('delta_interval.txt').write_text('\n'.join(str(v) for v in (D,L,U))+'\n')
    print('Certified delta bracket: width numerator',U-L,'denominator 2^5000')
