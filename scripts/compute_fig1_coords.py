"""High-precision 30-digit mpmath coordinate generator for Figure 1 (2 panels).
Runs separately from the zero-float SymPy verification suite.
"""

import mpmath as mp

mp.mp.dps = 30

print("=== PANEL A: CARLEMAN (1+1/x)^x / e ABSOLUTE ERRORS (x = 1..15) ===")
xs = [1, 2, 3, 4, 5, 6, 8, 10, 12, 15]
for x in xs:
    xv = mp.mpf(x)
    exact = (1 + 1 / xv) ** xv / mp.e
    w_yd = (2 * xv + 1) / (2 * xv + 2)
    w_up = (12 * xv + 5) / (12 * xv + 11)
    w_lo = (144 * xv**2 + 60 * xv - 5) / (144 * xv**2 + 132 * xv - 5)
    err_yd = abs(w_yd - exact)
    err_up = abs(w_up - exact)
    err_lo = abs(exact - w_lo)
    assert w_lo < exact < w_up < w_yd
    print(f"x={x:2d}: err_YD={mp.nstr(err_yd, 8)} | err_U={mp.nstr(err_up, 8)} | err_L={mp.nstr(err_lo, 8)}")

print("\n=== PANEL B: HARDY/COPSON & HILBERT SPECTRAL SANDWICHES (N = 2,3,4,6,8,12,16,24) ===")
Ns = [2, 3, 4, 6, 8, 12, 16, 24]
for N in Ns:
    B = mp.matrix([[mp.mpf(1) / max(i + 1, j + 1) for j in range(N)] for i in range(N)])
    lmax_B = max(mp.eigh(B, eigvals_only=True))
    HN = sum(mp.mpf(1) / k for k in range(1, N + 1))
    H32 = sum(mp.mpf(1) / (mp.mpf(k) ** mp.mpf("1.5")) for k in range(1, N + 1))
    H2 = sum(mp.mpf(1) / (k**2) for k in range(1, N + 1))
    lb_B = (4 * HN - 4 * H32 + H2) / HN
    ub_B = 4 - mp.mpf(2) / N
    assert lb_B <= lmax_B <= ub_B

    H = mp.matrix([[mp.mpf(1) / (i + j + 1) for j in range(N)] for i in range(N)])
    lmax_H = max(mp.eigh(H, eigvals_only=True))
    ub_H = mp.pi - 2 * mp.atan(1 / mp.sqrt(2 * N))
    assert lmax_H < ub_H < mp.pi
    print(
        f"N={N:2d}: lb_B={mp.nstr(lb_B, 7)} <= lmax_B={mp.nstr(lmax_B, 7)} <= ub_B={mp.nstr(ub_B, 7)}"
        f" || lmax_H={mp.nstr(lmax_H, 7)} < ub_H={mp.nstr(ub_H, 7)}"
    )
