"""Optional high-precision checks. Requires mpmath. Truncation is not a proof."""
from mpmath import mp
from math import factorial

mp.dps = 85
degree = 6
worst = mp.mpf(0)
cases = 0
for a in map(mp.mpc, ['2.5', '0.3', '-1.7', 0, 4, 1+2j, -0.5+0.75j]):
    for x in map(mp.mpf, ['0.2', '0.5', '0.8']):
        u = a*x/(1+x)
        z = mp.mpc('0.25', '-0.5')
        # Apply each exponential to polynomial coefficients in increasing order.
        coeff = [mp.mpc(i+1, (-1)**i) for i in range(degree+1)]
        p = coeff[:]
        for r in range(2, degree+1):
            c = -a*mp.polylog(1-r, -x)/factorial(r)
            p = [mp.fsum(p[i+r*j]*c**j*factorial(i+r*j) /
                         (factorial(j)*factorial(i))
                         for j in range((degree-i)//r+1))
                 for i in range(degree+1)]
        target = mp.polyval(p[::-1], z)
        w = (1+x)**(-a)
        values = []
        for k in range(1250):
            values.append(w*mp.polyval(coeff[::-1], z+k-u))
            w *= (a-k)*x/(k+1)
        error = abs(mp.fsum(values)-target)
        assert error < mp.mpf('1e-62'), (a,x,error)
        cases += 1
        worst = max(worst,error)
print(f'{cases} degree-six tests, 1250 terms, 85 decimal digits, max absolute discrepancy {mp.nstr(worst,5)}')
