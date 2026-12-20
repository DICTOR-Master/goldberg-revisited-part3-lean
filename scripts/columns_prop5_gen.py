# Goldberg Revisited Part III (DICTO, with Claude (Anthropic)), 20 Dec 2026: writes GoldbergRevisited/ColumnsProp5.lean and checks/ColumnsControlProp5.lean.
# Usage: python3 scripts/columns_prop5_gen.py GoldbergRevisited/ColumnsProp5.lean checks/ColumnsControlProp5.lean  (needs sympy)
# Generates GoldbergRevisited/ColumnsProp5.lean: the inclined prisms of Proposition 5 (paper #135 Version 2) from Proposition 3.
# Every identity is checked exactly here (sympy) and then proved in Lean by linear_combination with the cofactors found here.
import sympy as sp, re, sys
ATOMS={'s2':2,'s3':3,'s5':5,'s13':13,'s305':305}
sym={a:sp.Symbol(a) for a in ATOMS}; tsym=sp.Symbol('t'); sym['t']=tsym
def E(s): return sp.sympify(s, locals=sym, rational=True)
def val(x): return sp.N(x.subs({sym[a]:sp.sqrt(n) for a,n in ATOMS.items()}).subs(tsym,1),40)
def lean(s):  # proof text: sq3 for s3
    return re.sub(r'\bs3\b','sq3',s)
def leanS(s):  # statement text: explicit square roots
    s=re.sub(r'\bs3\b','sq3',s)
    for a,n in ATOMS.items():
        if a!='s3': s=re.sub(r'\b%s\b'%a,'Real.sqrt %d'%n,s)
    return s
def pstr(x): return lean(sp.sstr(sp.expand(x)).replace('**','^'))
def atoms_in(x): return [a for a in ATOMS if sym[a] in x.free_symbols]
def cert(G, extra_atoms=()):
    G=sp.expand(G)
    if G==0: return 'linear_combination (0 : ℝ) * sq3_mul'
    ats=sorted(set(atoms_in(G))|set(extra_atoms))
    gens=[sym[a] for a in ats]+[tsym]
    rels=[sym[a]**2-ATOMS[a] for a in ats]
    if not rels: raise Exception('nonzero rational residual %s'%G)
    Q,r=sp.reduced(G,rels,*gens)
    assert r==0, ('residual',G,r)
    return 'linear_combination '+' + '.join('(%s) * h%s'%(pstr(q),a[1:]) for q,a in zip(Q,ats) if q!=0)
def reduce_(x):
    x=sp.expand(x); ats=atoms_in(x)
    if not ats: return x
    return sp.reduced(x,[sym[a]**2-ATOMS[a] for a in ats],*[sym[a] for a in ats])[1]
TPL={ 't3':(['E'],["(0, 0)","(E/2 - 1, -s3*E/2)","(-1/2, -s3/2)","(1/2, -s3/2)","(E/2 + 1/2, s3*E/2 - s3/2)"]),
      't4':(['B1','B2'],["(0, 0)","(B1, B2)","(1, 0)","(B2 + 1, 1 - B1)","(-B2, B1)"]),
      't5':(['C1','C2'],["(0, 0)","(1/2, -s3/2)","(C1, C2)","(3*C1/2 - s3*C2/2 - 1, s3*C1/2 + 3*C2/2)","(1, 0)"]),
      't2':(['A2','B1','B2','L'],["(0, A2)","(B1, B2)","(B1 - L * (2 + B1), B2 + L * (A2 - B2))","(-1, -A2)","(B1 - L * (2 + B1) + 1, -(B2 + L * (A2 - B2)))"])}
CONS={'t3':["E","1 - E"], 't4':["-B2","B1 + B2","1 - B1 + B2"],
      't5':["s3 * C1 + C2","-(s3 * C1 + 3 * C2)","s3 * (C1 ^ 2 - C1 + C2 ^ 2) + C2"]}
def subst(tpl,names,args):
    for n,a in zip(names,args): tpl=re.sub(r'\b%s\b'%n,'(%s)'%a,tpl)
    return tpl
def corners(typ,args):
    names,tp=TPL[typ]; out=[]
    for c in tp:
        txt=subst(c,names,args); x,y=txt[1:-1].split(', ')
        out.append((txt,(E(x),E(y))))
    return out
BOUNDS={'s2':('1414/1000','1415/1000'),'s3':('1732/1000','1733/1000'),'s5':('2236/1000','2237/1000'),'s13':('3605/1000','3606/1000'),'s305':('17464249/1000000','17464250/1000000')}
def header(ats):
    L=[]
    for a in ats:
        n=ATOMS[a]; k=a[1:]
        if a=='s3':
            L+=["  have h3 : sq3 * sq3 = 3 := sq3_mul","  have h3p : 0 < sq3 := sq3_pos"]; nm='sq3'
        else:
            L+=["  obtain ⟨%s, h%sd⟩ : ∃ x : ℝ, x = Real.sqrt %d := ⟨_, rfl⟩"%(a,k,n),"  rw [← h%sd]"%k,
                "  have h%s : %s * %s = %d := by rw [h%sd]; exact Real.mul_self_sqrt (by norm_num)"%(k,a,a,n,k),
                "  have h%sp : 0 < %s := by rw [h%sd]; exact Real.sqrt_pos.mpr (by norm_num)"%(k,a,k)]; nm=a
        lo,hi=BOUNDS[a]
        L+=["  have h%slo : (%s : ℝ) < %s := by nlinarith [h%s, h%sp]"%(k,lo,nm,k,k),"  have h%shi : %s < (%s : ℝ) := by nlinarith [h%s, h%sp]"%(k,nm,hi,k,k)]
    return L
def facts(ats):
    out=[]
    for a in ats:
        k=a[1:]; out+=['h%s'%k,'h%sp'%k,'h%slo'%k,'h%shi'%k]
    if 's3' in ats and 's5' in ats: out+=['mul_pos h3p h5p','mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5lo)','mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5hi)','mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5hi)','mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5lo)']
    return ', '.join(out)
def posproof(txt, ats_all):
    x=E(txt); assert val(x)>0,('not positive',txt)
    r=reduce_(x); ats=atoms_in(x)
    if not ats: return '(by norm_num)'
    return '(by\n      have hr : %s = %s := by %s\n      nlinarith [hr, %s])'%(lean(txt.replace('**','^')),pstr(r),cert(x-r),facts(sorted(set(ats)|set(atoms_in(r)))))
def instance(name, doc, srctyp, srcargs, tgttyp, tgtargs, M, tv, mu, v, perm):
    src=corners(srctyp,srcargs); tgt=corners(tgttyp,tgtargs)
    m=[E(x) for x in M]; t=[E(x) for x in tv]; MU=E(mu); e1,e2,h=[E(x)*tsym for x in v]
    allexpr=[x for c in src for x in c[1]]+[x for c in tgt for x in c[1]]+m+t+[MU,e1,e2,h]
    ats=sorted({a for x in allexpr for a in atoms_in(x)})
    assert val(h)>0 and val(MU)>0
    D=e1**2+e2**2+h**2
    G=[(m[0]**2+m[2]**2)*D-MU*(e2**2+h**2), (m[0]*m[1]+m[2]*m[3])*D+MU*e1*e2, (m[1]**2+m[3]**2)*D-MU*(e1**2+h**2)]
    L=["/-- %s -/"%doc,
       "theorem %s {t : ℝ} (ht : 0 < t) :"%name,
       "    FillsSpace (inclPrism (%sS %s) (%s * t) (%s * t) (%s * t)) := by"%(srctyp,' '.join('(%s)'%leanS(a) for a in srcargs),*['(%s)'%leanS(x) for x in v])]
    L+=header(ats)
    tile={'t3':'t3_tilesPlane','t4':'t4_tilesPlane','t5':'t5_tilesPlane'}[tgttyp]
    names=TPL[tgttyp][0]
    cons=[posproof(subst(c,names,tgtargs),ats) for c in CONS[tgttyp]]
    L.append("  have hT : TilesPlane (toPl '' convexHull ℝ (%sS %s)) :="%(tgttyp,' '.join('(%s)'%lean(a) for a in tgtargs)))
    L.append("    %s %s"%(tile,'\n      '.join(cons)))
    L.append("  refine columns_fillsSpace_of_affine (T := %sS %s) (μ := %s)"%(tgttyp,' '.join('(%s)'%lean(a) for a in tgtargs),lean(mu)))
    L.append("    (m11 := %s) (m12 := %s) (m21 := %s) (m22 := %s) (t1 := %s) (t2 := %s)"%tuple(lean(x) for x in M+tv))
    hfact=facts(ats)
    L.append("    (by simp [%sS]) (by nlinarith [ht%s]) %s ?_ ?_ ?_ ?_ hT"%(srctyp, (', '+', '.join('mul_pos h%sp ht, mul_pos (sub_pos.mpr h%slo) ht'%(a[1:],a[1:]) for a in ats)) if ats else '', posproof(mu,ats)))
    for g in G: L.append("  · "+cert(g,ats))
    L.append("  · refine image5_perm _ %s ?_ ?_ ?_ ?_ ?_ ?_"%' '.join(lean(tgt[perm[i]][0]) for i in range(5)))
    for i in range(5):
        p=src[i][1]; q=tgt[perm[i]][1]
        g1=m[0]*p[0]+m[1]*p[1]+t[0]-q[0]; g2=m[2]*p[0]+m[3]*p[1]+t[1]-q[1]
        L.append("    · refine Prod.ext ?_ ?_ <;> dsimp only")
        L.append("      · "+cert(g1,ats)); L.append("      · "+cert(g2,ats))
    if perm==[0,1,2,3,4]: L.append("    · rfl")
    else: L.append("    · unfold %sS; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto"%tgttyp)
    return '\n'.join(L)+'\n'

def cr2(u,v): return u[0]*v[1]-u[1]*v[0]
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def instance_general(name, doc, srcargs, tgtargs, M, tv, K, perm):
    src=corners('t2',srcargs); tgt=corners('t2',tgtargs)
    m=[E(x) for x in M]; t=[E(x) for x in tv]; k=[E(x) for x in K]
    ats=['s305']
    P=[c[1] for c in tgt]; A,B,C,D,Ee=P
    conv=[cr2(sub(B,A),sub(C,A)),cr2(sub(B,A),sub(D,A)),cr2(sub(B,A),sub(Ee,A)),cr2(sub(C,B),sub(D,B)),cr2(sub(C,B),sub(Ee,B)),cr2(sub(C,B),sub(A,B)),
          cr2(sub(D,C),sub(Ee,C)),cr2(sub(D,C),sub(A,C)),cr2(sub(D,C),sub(B,C)),cr2(sub(Ee,D),sub(A,D)),cr2(sub(Ee,D),sub(B,D)),cr2(sub(Ee,D),sub(C,D)),
          cr2(sub(A,Ee),sub(B,Ee)),cr2(sub(A,Ee),sub(C,Ee)),cr2(sub(A,Ee),sub(D,Ee))]
    print('convexity values',[float(val(c)) for c in conv]); assert all(val(c)>0 for c in conv)
    l=E(tgtargs[3]); assert 0<val(l)<1
    det=m[0]*m[3]-m[1]*m[2]; print('det',val(det),'k12',val(k[1]))
    k1,k2,k3=[leanS(x) for x in K]; te='topEig (%s) (%s) (%s)'%(k1,k2,k3)
    L=["/-- %s -/"%doc,"theorem %s {s : ℝ} (hs : 0 < s) :"%name,
       "    FillsSpace (inclPrism (t2S %s)"%' '.join('(%s)'%a for a in srcargs),
       "      (s * (%s - (%s))) (s * (-(%s)))"%(te,k1,k2),
       "      (s * Real.sqrt ((%s - (%s)) * ((%s) + (%s) - %s)))) := by"%(te,k1,k1,k3,te)]
    L+=header(ats)
    ta=' '.join('(%s)'%lean(a) for a in tgtargs)
    L+=["  have hc : ConvexPos5 (t2A %s) (t2B %s) (t2C %s) (t2D %s) (t2E %s) := by"%(ta,ta,ta,ta,ta),
        "    unfold ConvexPos5","    simp only [t2A, t2B, t2C, t2D, t2E, cr2, Prod.fst_sub, Prod.snd_sub]",
        "    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [h305, h305p, h305lo, h305hi]",
        "  have hT : TilesPlane (toPl '' convexHull ℝ (t2S %s)) :="%ta,
        "    t2_tilesPlane (by norm_num) (by norm_num) hc",
        "  refine columns_fillsSpace_of_affine_image (T := t2S %s)"%ta,
        "    (m11 := %s) (m12 := %s) (m21 := %s) (m22 := %s) (t1 := %s) (t2 := %s)"%tuple(lean(x) for x in M+tv),
        "    (by simp [t2S]) (%s (by nlinarith [h305, h305p, h305lo, h305hi])) ?_ ?_ ?_ (Or.inl (%s (by nlinarith [h305, h305p, h305lo, h305hi]))) ?_ hT hs"%('ne_of_gt' if val(det)>0 else 'ne_of_lt','ne_of_gt' if val(k[1])>0 else 'ne_of_lt')]
    for g in (k[0]-(m[0]**2+m[2]**2), k[1]-(m[0]*m[1]+m[2]*m[3]), k[2]-(m[1]**2+m[3]**2)): L.append("  · "+cert(g,ats))
    nm=['t2A','t2B','t2C','t2D','t2E']
    L.append("  · refine image5_perm _ %s ?_ ?_ ?_ ?_ ?_ ?_"%' '.join('(%s %s)'%(nm[perm[i]],ta) for i in range(5)))
    for i in range(5):
        p=src[i][1]; q=tgt[perm[i]][1]
        g1=m[0]*p[0]+m[1]*p[1]+t[0]-q[0]; g2=m[2]*p[0]+m[3]*p[1]+t[1]-q[1]
        L.append("    · refine Prod.ext ?_ ?_ <;> simp only [t2A, t2B, t2C, t2D, t2E]")
        L.append("      · "+cert(g1,ats)); L.append("      · "+cert(g2,ats))
    L.append("    · unfold t2S; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto")
    return '\n'.join(L)+'\n'
HEAD='''module

public import GoldbergRevisited.ColumnsTypes

@[expose] public section

/-! The inclined prisms of Proposition 5 (Goldberg Revisited Part III, Version 2 of the paper, Section 4.8), by columns
(20 Dec 2026).

Proposition 5(b) of the paper: "P′ of another type, for one lean (and its mirror image): 7-III at e = 1/φ and 1/φ²,
type 5; 7-IV at (b1, b2) = (6/13, −4/13) and its mirror (7/13, −4/13), type 5; 7-V at (c1, c) = (5/4, −3/4), type 4;
7-V at ((7 + √5)/8, −(3 + √5)/8), type 3." (The paper's c is the second parameter of the Lean pentagon divided by √3.)

Each theorem here gives the member, the lateral vector `v = t (e₁, e₂, h)` (every `t > 0`, so every height), and proves
that the prism over the member with that lateral vector fills space, by Proposition 3 (`columns_fillsSpace_of_affine`):
an affine map `p ↦ M p + t₀` takes the corners of the member onto the corners of a pentagon of the named type in the
normal form of this entry (which tiles the plane, `ColumnsTypes`), and `Mᵀ M = μ (I − e eᵀ / |v|²)`, so `M P` is similar
to the projection of `P` along `v`. The leans are those of the paper (the squeeze `S = [[1, q], [q, r]]` there, after
the scaling of the second coordinate by 1/√3 for types 3 and 5, has the same ratio of eigenvalues, `cos θ`, and the
same axis); the numbers were found by exact computer algebra (study scripts) and every identity is proved here.
`prop5c_7II_example` is the example of Proposition 5(c). With Claude (Anthropic). -/

namespace GoldbergRevisited

open Set

'''
out=[HEAD]
out.append(instance('prop5b_7V_type4',
 "**Proposition 5(b), 7-V to type 4**: the prism over the type-5 pentagon `(c₁, c₂) = (5/4, −3√3/4)` with lateral vector `t (√3, −1, √2)` (`cos θ = 1/√3`) fills space: the squeezed pentagon is the type-4 pentagon `(b₁, b₂) = (7/13, −4/13)`",
 't5',['5/4','-(3*s3/4)'],'t4',['7/13','-4/13'],['-6/13','2*s3/39','-4/13','-(16*s3/39)'],['1','0'],'8/13',['s3','-1','s2'],[2,3,4,0,1]))
out.append(instance('prop5b_7V_type3',
 "**Proposition 5(b), 7-V to type 3**: the prism over the type-5 pentagon `(c₁, c₂) = ((7 + √5)/8, −√3 (3 + √5)/8)` with lateral vector `t (2√3, −2, √2)` (`cos θ = 1/3`) fills space: the squeezed pentagon is the type-3 pentagon `e = (√5 − 1)/2 = 1/φ`",
 't5',['(7+s5)/8','-(s3*(3+s5)/8)'],'t3',['(s5-1)/2'],['(1+s5)/4','s3*(11-s5)/12','-(s3*(3-s5)/4)','(3*s5-5)/4'],['0','0'],'9-3*s5',['2*s3','-2','s2'],[0,1,2,3,4]))
out.append(instance('prop5b_7IV_type5',
 "**Proposition 5(b), 7-IV to type 5**: the prism over the type-4 pentagon `(b₁, b₂) = (6/13, −4/13)` with lateral vector `t (1, −5, √13)` (`cos θ = 1/√3`) fills space: the squeezed pentagon is the type-5 pentagon `(c₁, c₂) = (5/4, −3√3/4)`",
 't4',['6/13','-4/13'],'t5',['5/4','-(3*s3/4)'],['2','-1/4','-(s3/2)','-(3*s3/4)'],['0','0'],'39/8',['1','-5','s13'],[0,4,3,2,1]))
out.append(instance('prop5b_7IV_type5_mirror',
 "**Proposition 5(b), 7-IV to type 5, the mirror member**: the prism over the type-4 pentagon `(b₁, b₂) = (7/13, −4/13)` with lateral vector `t (1, 5, √13)` fills space",
 't4',['7/13','-4/13'],'t5',['5/4','-(3*s3/4)'],['-2','-1/4','s3/2','-(3*s3/4)'],['2','-(s3/2)'],'39/8',['1','5','s13'],[3,4,0,1,2]))
out.append(instance('prop5b_7III_type5',
 "**Proposition 5(b), 7-III to type 5, `e = 1/φ²`**: the prism over the type-3 pentagon `e = (3 − √5)/2` with lateral vector `t (2√3, 4 − 2√5, √5 − 1)` (`cos θ = 1/3`) fills space: the squeezed pentagon is the type-5 pentagon `(c₁, c₂) = ((7 + √5)/8, −√3 (3 + √5)/8)`",
 't3',['(3-s5)/2'],'t5',['(7+s5)/8','-(s3*(3+s5)/8)'],['-(s5/4)','-(7*s3/12) - s3*s5/6','-(s3/4)','1/2 + s5/4'],['0','0'],'(9+3*s5)/4',['2*s3','4-2*s5','s5-1'],[0,4,3,2,1]))
out.append(instance('prop5b_7III_type5_mirror',
 "**Proposition 5(b), 7-III to type 5, `e = 1/φ`**: the prism over the type-3 pentagon `e = (√5 − 1)/2` with lateral vector `t (2√3, 2√5 − 4, √5 − 1)` fills space (the mirror of `prop5b_7III_type5`)",
 't3',['(s5-1)/2'],'t5',['(7+s5)/8','-(s3*(3+s5)/8)'],['s5/4','-(7*s3/12) - s3*s5/6','s3/4','1/2 + s5/4'],['0','0'],'(9+3*s5)/4',['2*s3','2*s5-4','s5-1'],[0,1,2,3,4]))
out.append(instance_general('prop5c_7II_example',
 "**Proposition 5(c), the example**: the type-2 pentagon `(a₂, b₁, b₂, l) = (1/3, −3/5, 1, 2/3)` leaning off its glide axes. An affine map (the squeeze `q = 1/2`, `r = 3/8 + √305/40` of the paper followed by a similarity) takes it onto the type-2 pentagon `(1/8 − √305/72, −22/27, −13/24 + 13√305/216, 1/4)` in normal form (the corners in another order); `K = Mᵀ M`, and the lateral vector is the one of `columns_fillsSpace_of_affine_image`, any positive multiple",
 ['1/3','-3/5','1','2/3'],['1/8 - s305/72','-22/27','-13/24 + 13*s305/216','1/4'],['5/9','2/3','5/8 - 5*s305/72','3/16 - s305/48'],['-1/3','5/16 - 5*s305/144'],
 ['625/288 - 25*s305/288','535/576 - 5*s305/192','235/384 - s305/128'],[4,0,1,2,3]))
out.append('end GoldbergRevisited\n')
open(sys.argv[1],'w').write('\n'.join(out))
# failing controls: each instance with the member perturbed (first parameter + 1/100), the proof kept
ctl=['import GoldbergRevisited.ColumnsProp5','/-! Failing controls for the inclined prisms of Proposition 5: each theorem of `ColumnsProp5` with the member perturbed','(first parameter raised by 1/100) and the same proof. Every theorem below must be REJECTED (seven theorems, each with errors).','Run: `lake env lean checks/ColumnsControlProp5.lean`. -/','namespace GoldbergRevisited','open Set','']
n=0
for blk in out[1:-1]:
    m=re.search(r'theorem (\w+) ', blk); nm=m.group(1)
    b2=blk.replace('theorem '+nm, 'theorem '+nm+'_control',1)
    b3=re.sub(r'\(inclPrism \((t\dS) \(', lambda mm: '(inclPrism (%s (1/100 + '%mm.group(1), b2, count=1)
    assert b3!=b2; ctl.append(b3); n+=1
ctl.append('end GoldbergRevisited\n')
open(sys.argv[2],'w').write('\n'.join(ctl)); print('controls',n)
print('written')
