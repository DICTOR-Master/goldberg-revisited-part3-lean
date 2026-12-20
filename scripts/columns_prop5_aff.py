# Goldberg Revisited Part III (DICTO, with Claude (Anthropic)), 20 Dec 2026: affine maps from the 7-III members e = 1/phi, 1/phi^2 onto type-5 pentagons (needs sympy)
# all affine maps from a source pentagon onto a type-5 (or type-3) normal-form pentagon: three corners of the normal form are fixed
import sympy as sp, itertools
from columns_prop5_fit import t3S,t4S,t5S,t2S,s3,simp
R=sp.Rational; s5=sp.sqrt(5)
def affine_from(src3, dst3):
    # M p + t with src3[i] -> dst3[i]
    A=sp.Matrix([[src3[0][0],src3[0][1],1],[src3[1][0],src3[1][1],1],[src3[2][0],src3[2][1],1]])
    sol=[A.LUsolve(sp.Matrix([d[j] for d in dst3])) for j in (0,1)]
    M=sp.Matrix([[sol[0][0],sol[0][1]],[sol[1][0],sol[1][1]]]); t=sp.Matrix([sol[0][2],sol[1][2]])
    return M,t
def to5(P,name):
    for k in range(5):
        for d in (1,-1):
            L=[P[(k+d*i)%5] for i in range(5)]   # L[i] -> normal corner i
            M,t=affine_from([L[0],L[1],L[4]],[(0,0),(R(1,2),-s3/2),(1,0)])
            c=M*sp.Matrix(L[2])+t; c1,c2=c[0],c[1]
            D=M*sp.Matrix(L[3])+t
            res=[D[0]-(3*c1/2-s3*c2/2-1), D[1]-(s3*c1/2+3*c2/2)]
            if all(abs(sp.N(x,40))<1e-30 for x in res):
                cons=[s3*c1+c2, -(s3*c1+3*c2), s3*(c1**2-c1+c2**2)+c2]
                ok=all(sp.N(x)>0 for x in cons)
                print(name,'k,d',k,d,'c',sp.N(c1,12),sp.N(c2,12),'convexOK',ok,'det',sp.N(M.det(),8))
                if ok:
                    M=M.applyfunc(simp); t=t.applyfunc(simp); print('  c1',simp(c1),'c2',simp(c2)); print('  M',M.tolist(),'t',t.T.tolist())
                    K=(M.T*M).applyfunc(simp); print('  K',K.tolist())
for e0,nm in (((3-s5)/2,'7-III e=1/phi^2'),((s5-1)/2,'7-III e=1/phi')):
    to5(t3S(e0),nm)
