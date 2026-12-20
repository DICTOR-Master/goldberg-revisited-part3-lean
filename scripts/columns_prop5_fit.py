# Goldberg Revisited Part III (DICTO, with Claude (Anthropic)), 20 Dec 2026: finds the data used by columns_prop5_gen.py.
# Usage: python3 scripts/columns_prop5_fit.py A|B|C|E  (needs sympy)
# Exact fit of a squeezed pentagon to the normal form of a tiling type (Proposition 5 instances). sympy, exact radicals.
import sympy as sp, sys
s3 = sp.sqrt(3); I = sp.I
def t3S(e): return [(0,0),(e/2-1,-s3*e/2),(-sp.Rational(1,2),-s3/2),(sp.Rational(1,2),-s3/2),(e/2+sp.Rational(1,2),s3*e/2-s3/2)]
def t4S(b1,b2): return [(0,0),(b1,b2),(1,0),(b2+1,1-b1),(-b2,b1)]
def t5S(c1,c2): return [(0,0),(sp.Rational(1,2),-s3/2),(c1,c2),(3*c1/2-s3*c2/2-1,s3*c1/2+3*c2/2),(1,0)]
def t2S(a2,b1,b2,l):
    C=(b1-l*(2+b1), b2+l*(a2-b2)); return [(0,a2),(b1,b2),C,(-1,-a2),(C[0]+1,-C[1])]
def Z(p): return sp.sympify(p[0])+I*sp.sympify(p[1])
def isz(x): return abs(sp.N(x,50))<1e-40
def cj(z): return sp.conjugate(z)
def fits(P, typ):
    out=[]
    for k in range(5):
        for d in (1,-1):
            L=[Z(P[(k+d*i)%5]) for i in range(5)]
            def mk(a,b,za,zb):
                La=L[a]; lam=(zb-za)/(L[b]-La)
                if d==1: return lambda z: za+lam*(z-La)
                # mirrored: conj first
                lam2=(zb-za)/(cj(L[b])-cj(La)); return lambda z: za+lam2*(cj(z)-cj(La))
            try:
                if typ==4:
                    f=mk(0,2,sp.Integer(0),sp.Integer(1)); b=f(L[1]); b1,b2=sp.re(b),sp.im(b)
                    T=[Z(p) for p in t4S(b1,b2)]; par=(b1,b2); cons=[-b2, b1+b2, 1-b1+b2]; strict=[0,1,1]
                elif typ==5:
                    f=mk(0,4,sp.Integer(0),sp.Integer(1)); c=f(L[2]); c1,c2=sp.re(c),sp.im(c)
                    T=[Z(p) for p in t5S(c1,c2)]; par=(c1,c2); cons=[s3*c1+c2, -(s3*c1+3*c2), s3*(c1**2-c1+c2**2)+c2]; strict=[1,1,1]
                elif typ==3:
                    f=mk(2,3,-sp.Rational(1,2)-I*s3/2,sp.Rational(1,2)-I*s3/2); e=2*(sp.re(f(L[1]))+1)
                    T=[Z(p) for p in t3S(e)]; par=(e,); cons=[e,1-e]; strict=[1,1]
                elif typ==2:
                    A,B,C,D,E=L; m1=(D+A)/2; m2=(C+E)/2; dd=m2-m1
                    if isz(dd): continue
                    u=dd/sp.Abs(dd)
                    for sg in (1,-1):
                        uu=sg*u; proj=sp.re((A-D)*cj(uu))
                        if isz(proj): continue
                        if d==1: f=lambda z,uu=uu,proj=proj,m1=m1: (z-m1)*cj(uu)/proj
                        else: f=lambda z,uu=uu,proj=proj,m1=m1: cj((z-m1)*cj(uu)/proj)
                        g=lambda z,f=f: f(z)-sp.Rational(1,2)
                        a2=sp.im(g(A)); b=g(B); b1,b2=sp.re(b),sp.im(b); Dp=-2+I*a2
                        if isz(Dp-b): continue
                        l=(g(C)-b)/(Dp-b)
                        if not isz(sp.im(l)): continue
                        l=sp.re(l); T=[Z(p) for p in t2S(a2,b1,b2,l)]
                        if all(isz(g(L[i])-T[i]) for i in range(5)) and 0<sp.N(l)<1:
                            out.append((k,d,(a2,b1,b2,l),g,L))
                    continue
            except ZeroDivisionError: continue
            if all(isz(f(L[i])-T[i]) for i in range(5)) and all((sp.N(c)>0) if st else (sp.N(c)>=-1e-40) for c,st in zip(cons,strict)):
                out.append((k,d,par,f,L))
    return out
def simp(x):
    x=sp.nsimplify(sp.simplify(sp.radsimp(sp.expand(x)))); return sp.simplify(x)
def run(name, P, pre, q, r, typ):
    # P Lean corners; pre = scale of y before S (1 or 1/sqrt3); image = S*diag(1,pre)*p
    Sm=sp.Matrix([[1,q],[q,r]])*sp.diag(1,pre)
    Pp=[tuple(Sm*sp.Matrix(p)) for p in P]
    res=fits(Pp,typ)
    print('==',name,'type',typ,'fits:',len(res))
    for (k,d,par,f,L) in res:
        par=[simp(sp.re(x)) for x in par]
        # affine map on Lean coords: p -> f(Z(S pre p))
        img=[f(Z(Sm*sp.Matrix(p))) for p in [(0,0),(1,0),(0,1)]]
        t=img[0]; c1=img[1]-t; c2=img[2]-t
        M=sp.Matrix([[sp.re(c1),sp.re(c2)],[sp.im(c1),sp.im(c2)]]).applyfunc(simp); tt=[simp(sp.re(t)),simp(sp.im(t))]
        K=(M.T*M).applyfunc(simp); tr=simp(K.trace()); det=simp(K.det()); disc=simp(tr**2-4*det)
        mu=simp((tr+sp.sqrt(disc))/2); lmin=simp((tr-sp.sqrt(disc))/2)
        e1=simp(mu-K[0,0]); e2=simp(-K[0,1]); h2=simp((mu-K[0,0])*lmin)
        print(' labelling k,d',k,d,'params',par,[sp.N(x,8) for x in par])
        print('  M',M.tolist(),'t',tt)
        print('  K',K.tolist(),'mu',mu,'lmin',lmin,'cos^2',simp(lmin/mu))
        print('  e',(e1,e2),'h^2',h2, 'num', sp.N(e1,8),sp.N(e2,8),sp.N(sp.sqrt(h2),8))
        inv=[0]*5
        for i in range(5): inv[(k+d*i)%5]=i
        print('  Lean corner i -> normal corner:',inv)
        for i in range(5):
            zi=M*sp.Matrix(P[i])+sp.Matrix(tt)
            print('   corner',i,'->',[simp(x) for x in zi])
if __name__=='__main__':
    R=sp.Rational; s5=sp.sqrt(5)
    which=sys.argv[1]
    if which=='A':
        for q in (R(1,3),-R(1,3)): run('7-V(5/4,-3s3/4) q=%s'%q, t5S(R(5,4),-3*s3/4), 1/s3, q, R(7,3), 4)
    if which=='B':
        for q in (s3-1,1-s3): run('7-V((7+s5)/8,..) q=%s'%q, t5S((7+s5)/8,-s3*(3+s5)/8), 1/s3, q, 3*s3-2, 3)
    if which=='C':
        r=(25+312*s3)/937
        for b1,q in ((R(6,13),5*(1-r)/24),(R(7,13),-5*(1-r)/24),(R(6,13),-5*(1-r)/24),(R(7,13),5*(1-r)/24)):
            run('7-IV(%s,-4/13) q=%s'%(b1,sp.N(q,6)), t4S(b1,-R(4,13)), 1, q, r, 5)
    if which=='E':
        r=R(3,8)+sp.sqrt(305)/40
        run('7-II(1/3,-3/5,1,2/3)', t2S(R(1,3),-R(3,5),1,R(2,3)), 1, R(1,2), r, 2)
