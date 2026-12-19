# Exact check (sympy, symbolic in t) that the corner polynomials t6*, t7*, t8* of Challenge.lean are Kershner's
# pentagons of types 6, 7 and 8: the side relations as identities of squared lengths, and the angle relations as
# identities of unit complex numbers (turn at each corner), together with the meaning of t.
import sympy as sp
t = sp.symbols('t', real=True)
P = {6: [(2*t**5-28*t**3+2*t, t**6-15*t**4-49*t**2-1), (-2*t**5+28*t**3-2*t, -3*t**6-55*t**4-21*t**2-1),
         (-2*t**5+28*t**3-2*t, -t**6-17*t**4+17*t**2+1), (-6*t**5-44*t**3-6*t, t**6+17*t**4-17*t**2-1),
         (-18*t**5-52*t**3-2*t, -3*t**6-7*t**4-37*t**2-1)],
     7: [(t**6-29*t**4+3*t**2+1, -t**7-15*t**5-11*t**3+3*t), (7*t**6-19*t**4+5*t**2-1, t**7-9*t**5-5*t**3+5*t),
         (-3*t**6-25*t**4+7*t**2-3, -t**7+t**5+5*t**3+3*t), (-t**6-35*t**4-3*t**2-1, t**7+15*t**5+11*t**3-3*t),
         (-t**6-19*t**4+13*t**2-1, t**7-t**5-5*t**3-3*t)],
     8: [(t**4-12*t**2+3, -6*t**3-6*t), (-t**4-8*t**2+9, 2*t**3+2*t), (t**4+4*t**2+3, 2*t**3+18*t),
         (-t**4-4*t**2-3, -2*t**3+14*t), (-t**4-20*t**2-3, -2*t**3-2*t)]}
I = sp.I
ok = True
def posreal(name, w):
    # w is a positive real number for every t > 0 (identity Im w = 0, and Re w factored)
    global ok
    w = sp.expand(w); im = sp.factor(sp.im(w)); re = sp.factor(sp.re(w))
    r = im == 0
    ok &= r; print(('  ok  ' if r else '  FAIL ') + name + ':  Im = ' + str(im) + ',  Re = ' + str(re))
def same(name, a, b):
    global ok
    r = sp.expand(a - b) == 0
    ok &= r; print(('  ok  ' if r else '  FAIL ') + name)
for k, V in P.items():
    Z = [x + I*y for x, y in V]
    s2 = lambda i: sp.expand((V[(i+1) % 5][0]-V[i][0])**2 + (V[(i+1) % 5][1]-V[i][1])**2)
    # the interior angle X at corner i is the argument of q = (previous corner - corner)/(next corner - corner);
    # multiplying by the conjugate square of the denominator keeps the argument and clears it
    def q(i):
        u = Z[(i+1) % 5] - Z[i]; w = Z[(i-1) % 5] - Z[i]
        return sp.expand(w * sp.conjugate(u))
    cj = sp.conjugate
    A, B, C, D, E = range(5); AB, BC, CD, DE, EA = range(5)
    print('type', k)
    if k == 6:
        same('EA = AB', s2(EA), s2(AB)); same('DE = AB', s2(DE), s2(AB)); same('BC = CD', s2(BC), s2(CD))
        posreal('A = 2C: arg q_A - 2 arg q_C = 0', q(A) * cj(q(C))**2)
        posreal('A + B + D = 2 pi', q(A) * q(B) * q(D))
        posreal('t = tan(C/2): arg q_C = 2 arg(1 + i t)', q(C) * cj((1 + I*t)**2))
    if k == 7:
        same('EA = AB', s2(EA), s2(AB)); same('BC = AB', s2(BC), s2(AB)); same('CD = AB', s2(CD), s2(AB))
        posreal('2B + C = 2 pi', q(B)**2 * q(C))
        posreal('2D + A = 2 pi', q(D)**2 * q(A))
        posreal('t = cot(B/2): arg q_B = 2 arg(t + i)', q(B) * cj((t + I)**2))
    if k == 8:
        same('EA = AB', s2(EA), s2(AB)); same('BC = AB', s2(BC), s2(AB)); same('CD = AB', s2(CD), s2(AB))
        posreal('2A + B = 2 pi', q(A)**2 * q(B))
        posreal('2D + C = 2 pi', q(D)**2 * q(C))
        posreal('t = cot(A/2): arg q_A = 2 arg(t + i)', q(A) * cj((t + I)**2))
print('ALL OK' if ok else 'SOME FAILED')
