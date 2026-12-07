"""
Zero-float exact symbolic verification suite for:
  "Exact Discrete-to-Integral Inequality Geometry:
   Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit
   Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp
   Even/Odd Two-Endpoint Discrete Opial Inequalities"

Strictly zero floating-point literals, zero `.evalf()`, zero `.n()`, zero `float()`.
Every return value is dynamically computed from exact SymPy rational/symbolic objects.
Self-audited via Python AST (`assert_zero_float_ast`).
"""

from __future__ import annotations

import ast
import pathlib
import sympy as sp


def assert_zero_float_ast(filepath: pathlib.Path | None = None) -> dict[str, int | str]:
    """Verify via AST that this script contains zero float literals or float coercions."""
    target = filepath if filepath is not None else pathlib.Path(__file__)
    tree = ast.parse(target.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    evalf_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("evalf", "n"):
                evalf_calls += 1
    assert float_literals == 0, f"Forbidden float literals: {float_literals}"
    assert float_calls == 0, f"Forbidden float() calls: {float_calls}"
    assert evalf_calls == 0, f"Forbidden .evalf()/.n() calls: {evalf_calls}"
    return {
        "status": "ZERO_FLOAT_AST_CLEAN",
        "float_literals": float_literals,
        "float_calls": float_calls,
        "evalf_calls": evalf_calls,
    }


def verify_section2_carleman_pade() -> dict[str, str]:
    """Verify Theorem 2.1: Carleman-Redheffer weights, exact O(x^-3)/O(x^-4) Pade
    second-derivative quotients, asymptotic series, and ordering below Yang-Debnath."""
    x, u = sp.symbols("x u", positive=True)

    # 1. Exact Carleman-Redheffer weight product prod_{k=1}^n k*(1+1/k)^k = (n+1)^n for n=1..8
    prod_checks = []
    for n in range(1, 9):
        lhs_p = sp.Integer(1)
        for k in range(1, n + 1):
            lhs_p *= k * sp.Rational(k + 1, k) ** k
        rhs_p = sp.Integer(n + 1) ** n
        assert sp.simplify(lhs_p - rhs_p) == 0
        prod_checks.append(str(lhs_p))

    # 2. Exact upper bound f_U(x) = x ln(1+1/x) - 1 - ln((12x+5)/(12x+11))
    f_u = x * sp.log(1 + 1 / x) - 1 - sp.log((12 * x + 5) / (12 * x + 11))
    f_u_pp = sp.factor(sp.diff(f_u, x, 2))
    expected_fu_pp = -(4320 * x**2 + 7296 * x + 3025) / (
        x * (x + 1) ** 2 * (12 * x + 5) ** 2 * (12 * x + 11) ** 2
    )
    assert sp.simplify(f_u_pp - expected_fu_pp) == 0
    ser_fu = sp.series(f_u, x, sp.oo, 5).removeO()
    c_u3 = sp.simplify(ser_fu.coeff(x, -3))
    c_u4 = sp.simplify(ser_fu.coeff(x, -4))
    assert c_u3 == sp.Rational(-5, 288)
    assert c_u4 == sp.Rational(67, 2160)

    # 3. Exact lower bound g_L(x) = x ln(1+1/x) - 1 - ln((144x^2+60x-5)/(144x^2+132x-5))
    g_l = x * sp.log(1 + 1 / x) - 1 - sp.log((144 * x**2 + 60 * x - 5) / (144 * x**2 + 132 * x - 5))
    g_l_pp = sp.factor(sp.diff(g_l, x, 2))
    expected_gl_pp = (
        67682304 * x**5
        + 123690240 * x**4
        + 58821120 * x**3
        + 2210400 * x**2
        - 297600 * x
        - 625
    ) / (
        x
        * (x + 1) ** 2
        * (144 * x**2 + 60 * x - 5) ** 2
        * (144 * x**2 + 132 * x - 5) ** 2
    )
    assert sp.simplify(g_l_pp - expected_gl_pp) == 0
    shifted_num = sp.Poly(sp.expand(sp.numer(g_l_pp).subs(x, u + 1)), u)
    shifted_coeffs = [int(c) for c in shifted_num.all_coeffs()]
    assert all(c > 0 for c in shifted_coeffs)
    ser_gl = sp.series(g_l, x, sp.oo, 6).removeO()
    c_l4 = sp.simplify(ser_gl.coeff(x, -4))
    c_l5 = sp.simplify(ser_gl.coeff(x, -5))
    assert c_l4 == sp.Rational(17, 2160)
    assert c_l5 == sp.Rational(-3089, 207360)

    # 4. Exact continued-fraction expansion of 1/(1 - (1+1/x)^x / e)
    cf_ser = sp.series(1 / (1 - sp.exp(x * sp.log(1 + 1 / x) - 1)), x, sp.oo, 3).removeO()
    assert sp.simplify(cf_ser - (2 * x + sp.Rational(11, 6) - sp.Rational(5, 72) / x + sp.Rational(17, 540) / x**2)) == 0

    # 5. Exact strict ordering of rational weights
    w_lo = (144 * x**2 + 60 * x - 5) / (144 * x**2 + 132 * x - 5)
    w_up = (12 * x + 5) / (12 * x + 11)
    w_yd = (2 * x + 1) / (2 * x + 2)
    diff_1 = sp.factor(w_up - w_lo)
    diff_2 = sp.factor(w_yd - w_up)
    assert sp.simplify(diff_1 - 30 / ((12 * x + 11) * (144 * x**2 + 132 * x - 5))) == 0
    assert sp.simplify(diff_2 - 1 / (2 * (x + 1) * (12 * x + 11))) == 0

    return {
        "prod_n8": prod_checks[-1],
        "c_u3": str(c_u3),
        "c_u4": str(c_u4),
        "c_l4": str(c_l4),
        "c_l5": str(c_l5),
        "shifted_const_term": str(shifted_coeffs[-1]),
    }


def verify_section3_hardy_gram() -> dict[str, str]:
    """Verify Theorem 3.1: Finite-N Hardy deficit identity, forward Wallis extremal,
    exact tridiagonal inverses (A^(N))^-1 and (B^(N))^-1, determinants, traces, Frobenius norms."""
    # 1. Exact finite-N Hardy deficit identity for N = 1..6
    wallis_rqs = []
    for N in range(1, 7):
        a = sp.symbols(f"a1:{N+1}")
        t = [sum(a[:n]) / n for n in range(1, N + 1)]
        lhs = 4 * sum(ak**2 for ak in a) - sum(tk**2 for tk in t)
        rhs = (
            2 * N * t[-1] ** 2
            + sum(t[n - 1] ** 2 / (2 * n - 1) for n in range(1, N + 1))
            + sum(
                2 * (n - 1) * (2 * n - 1) * (t[n - 2] - sp.Rational(2 * n, 2 * n - 1) * t[n - 1]) ** 2
                for n in range(2, N + 1)
            )
        )
        assert sp.simplify(lhs - rhs) == 0

        # Check forward Wallis extremal t_n = (2n-1)!!/(2n)!! annihilates all interior squares
        tw = [sp.Rational(1, 2)]
        for n in range(2, N + 1):
            tw.append(tw[-1] * sp.Rational(2 * n - 1, 2 * n))
        aw = [tw[0]] + [n * tw[n - 1] - (n - 1) * tw[n - 2] for n in range(2, N + 1)]
        sq_sum = sum(
            2 * (n - 1) * (2 * n - 1) * (tw[n - 2] - sp.Rational(2 * n, 2 * n - 1) * tw[n - 1]) ** 2
            for n in range(2, N + 1)
        )
        assert sq_sum == 0
        wallis_rqs.append(str(sp.simplify(sum(x**2 for x in tw) / sum(x**2 for x in aw))))

    # 2. Exact dual Gram matrices A^(N) = C_N^T C_N and B^(N) = C_N C_N^T for N = 1..6
    inv_traces = []
    dets = []
    frob_B = []
    for N in range(1, 7):
        C = sp.Matrix(N, N, lambda i, j: sp.Rational(1, i + 1) if j <= i else sp.Integer(0))
        A = C.T * C
        B = C * C.T
        B_formula = sp.Matrix(N, N, lambda i, j: sp.Rational(1, max(i + 1, j + 1)))
        assert B == B_formula

        det_A = A.det()
        det_B = B.det()
        expected_det = sp.Rational(1, sp.factorial(N) ** 2)
        assert det_A == expected_det and det_B == expected_det
        dets.append(str(det_A))

        HN = sum(sp.Rational(1, k) for k in range(1, N + 1))
        HN2 = sum(sp.Rational(1, k**2) for k in range(1, N + 1))
        assert A.trace() == HN and B.trace() == HN
        assert (B * B).trace() == 2 * HN - HN2
        frob_B.append(str((B * B).trace()))

        # Exact integer tridiagonal inverses
        Ainv_exp = sp.Matrix(
            N,
            N,
            lambda i, j: sp.Integer(2 * (i + 1) ** 2 - 2 * (i + 1) + 1)
            if i == j
            else (sp.Integer(-((min(i, j) + 1) ** 2)) if abs(i - j) == 1 else sp.Integer(0)),
        )
        Binv_exp = sp.Matrix(
            N,
            N,
            lambda i, j: (sp.Integer(N**2) if i == N - 1 else sp.Integer(2 * (i + 1) ** 2))
            if i == j
            else (
                sp.Integer(-(min(i, j) + 1) * (min(i, j) + 2))
                if abs(i - j) == 1
                else sp.Integer(0)
            ),
        )
        assert Ainv_exp * A == sp.eye(N)
        assert Binv_exp * B == sp.eye(N)
        tr_inv = sp.Rational(N * (2 * N**2 + 1), 3)
        assert Ainv_exp.trace() == tr_inv and Binv_exp.trace() == tr_inv
        inv_traces.append(str(tr_inv))

    return {
        "wallis_rq_N6": wallis_rqs[-1],
        "det_N6": dets[-1],
        "inv_trace_N6": inv_traces[-1],
        "frob_B_N6": frob_B[-1],
    }


def verify_section4_copson_dual() -> dict[str, str]:
    """Verify Theorem 4.1: Exact finite-N Copson dual L^2 deficit identity and
    reciprocal Wallis extremal annihilation for N = 1..6."""
    dual_rqs = []
    for N in range(1, 7):
        b = sp.symbols(f"b1:{N+1}")
        T = [sum(b[n - 1] / n for n in range(k, N + 1)) for k in range(1, N + 1)]
        lhs = 4 * sum(bk**2 for bk in b) - sum(Tk**2 for Tk in T)
        rhs = (
            sp.Rational(8 * N**3, 2 * N + 1) * T[-1] ** 2
            + sum(T[k - 1] ** 2 / (2 * k + 1) for k in range(1, N + 1))
            + sum(
                2 * k * (2 * k + 1) * (T[k] - sp.Rational(2 * k, 2 * k + 1) * T[k - 1]) ** 2
                for k in range(1, N)
            )
        )
        assert sp.simplify(lhs - rhs) == 0

        # Reciprocal Wallis extremal: T_k = prod_{j=1}^{k-1} 2j/(2j+1)
        Tw = [sp.Integer(1)]
        for k in range(1, N):
            Tw.append(Tw[-1] * sp.Rational(2 * k, 2 * k + 1))
        Tw_ext = Tw + [sp.Integer(0)]
        bw = [k * (Tw_ext[k - 1] - Tw_ext[k]) for k in range(1, N + 1)]
        sq_int = sum(
            2 * k * (2 * k + 1) * (Tw[k] - sp.Rational(2 * k, 2 * k + 1) * Tw[k - 1]) ** 2
            for k in range(1, N)
        )
        assert sq_int == 0
        dual_rqs.append(str(sp.simplify(sum(x**2 for x in Tw) / sum(x**2 for x in bw))))

    return {"dual_wallis_rq_N5": dual_rqs[4], "dual_wallis_rq_N6": dual_rqs[5]}


def verify_section5_hilbert_matrix() -> dict[str, str]:
    """Verify Theorem 5.1: Hilbert Schur-midpoint convexity, partial-fraction inverse
    row-sum law 1^T (H^(N))^-1 1 = N^2, Cauchy determinant step, and exact diagonal."""
    t, c, N_sym = sp.symbols("t c N", positive=True)
    fk = 1 / ((t + c) * sp.sqrt(t))
    fk_pp = sp.factor(sp.diff(fk, t, 2))
    expected_fk_pp = (3 * c**2 + 10 * c * t + 15 * t**2) / (4 * t ** sp.Rational(5, 2) * (c + t) ** 3)
    assert sp.simplify(fk_pp - expected_fk_pp) == 0
    integ = sp.simplify(sp.integrate(fk, (t, 0, N_sym)))
    assert sp.simplify(integ - 2 * sp.atan(sp.sqrt(N_sym / c)) / sp.sqrt(c)) == 0

    det_prev = None
    max_diags = []
    sums_one = []
    for N in range(1, 7):
        H = sp.Matrix(N, N, lambda i, j: sp.Rational(1, i + j + 1))
        Hinv = H.inv()
        s_one = sum(Hinv)
        assert s_one == N**2
        sums_one.append(str(s_one))

        # Verify partial-fraction residue vector v = H^-1 * 1
        v_form = sp.Matrix(
            [
                (-1) ** (N - j)
                * sp.factorial(N + j - 1)
                / (sp.factorial(j - 1) ** 2 * sp.factorial(N - j))
                for j in range(1, N + 1)
            ]
        )
        assert H * v_form == sp.ones(N, 1)
        assert sum(v_form) == N**2

        # Verify exact diagonal formula [(H^(N))^-1]_{kk}
        diag_act = [Hinv[k - 1, k - 1] for k in range(1, N + 1)]
        diag_form = [
            (2 * k - 1) * sp.binomial(N + k - 1, N - k) ** 2 * sp.binomial(2 * k - 2, k - 1) ** 2
            for k in range(1, N + 1)
        ]
        assert diag_act == diag_form
        max_diags.append(str(max(diag_act)))

        det_cur = H.det()
        if det_prev is not None:
            m = N - 1
            step_ratio = sp.simplify(det_cur / det_prev)
            expected_step = sp.Rational(1, (2 * m + 1) * sp.binomial(2 * m, m) ** 2)
            assert step_ratio == expected_step
        det_prev = det_cur

    return {
        "inv_sum_N6": sums_one[-1],
        "max_diag_N6": max_diags[-1],
        "det_H6": str(det_prev),
    }


def verify_section6_opial_identities() -> dict[str, str]:
    """Verify Theorem 6.1: Exact 1-endpoint right/left/midpoint SOS deficit identities,
    sign-flip reduction, and exact sharp even/odd 2-endpoint midpoint constant
    floor(N/2)*ceil(N/2)/N achieved by asymmetric/symmetric tents."""
    # 1. Exact 1-endpoint right/left/midpoint SOS identities for N = 1..5
    for N in range(1, 6):
        ds = sp.symbols(f"d1:{N+1}", positive=True)
        xs = [sum(ds[:k]) for k in range(1, N + 1)]
        xs_l = [sp.Integer(0)] + xs[:-1]
        sos = sp.Rational(1, 2) * sum((ds[i] - ds[j]) ** 2 for i in range(N) for j in range(i + 1, N))
        lhs_r = sp.Rational(N + 1, 2) * sum(d**2 for d in ds) - sum(xs[k] * ds[k] for k in range(N))
        lhs_l = sp.Rational(N - 1, 2) * sum(d**2 for d in ds) - sum(xs_l[k] * ds[k] for k in range(N))
        lhs_m = sp.Rational(N, 2) * sum(d**2 for d in ds) - sum(
            sp.Rational(1, 2) * (xs_l[k] + xs[k]) * ds[k] for k in range(N)
        )
        assert sp.expand(lhs_r - sos) == 0
        assert sp.expand(lhs_l - sos) == 0
        assert sp.expand(lhs_m - sos) == 0

    # 1b. Signed-increment verification & left-Opial rigidity counterexample d=(c,...,c,-c)
    for N in range(2, 6):
        d_signed = [sp.Integer(1)] * (N - 1) + [sp.Integer(-1)]
        x_s = [sum(d_signed[:k]) for k in range(1, N + 1)]
        x_sl = [sp.Integer(0)] + x_s[:-1]
        X_s = [sum(abs(v) for v in d_signed[:k]) for k in range(1, N + 1)]
        X_sl = [sp.Integer(0)] + X_s[:-1]
        # Left-Opial deficit vanishes identically for d=(1,...,1,-1)!
        left_gap = sp.Rational(N - 1, 2) * sum(v**2 for v in d_signed) - sum(
            abs(x_sl[k]) * abs(d_signed[k]) for k in range(N)
        )
        assert left_gap == 0
        # Right-Opial deficit equals positive sign-oscillation term (X_N - |x_N|)|d_N| = 2 > 0!
        right_gap = sp.Rational(N + 1, 2) * sum(v**2 for v in d_signed) - sum(
            abs(x_s[k]) * abs(d_signed[k]) for k in range(N)
        )
        right_osc = sum((X_s[k] - abs(x_s[k])) * abs(d_signed[k]) for k in range(N))
        assert right_gap == right_osc and right_gap == 2
        # Midpoint-Opial deficit equals 1 > 0!
        mid_gap = sp.Rational(N, 2) * sum(v**2 for v in d_signed) - sum(
            sp.Rational(1, 2) * (abs(x_sl[k]) + abs(x_s[k])) * abs(d_signed[k]) for k in range(N)
        )
        assert mid_gap == 1

    # 2. Sign-flip excess identity for a >= b >= 0 and arbitrary C
    a, b, C = sp.symbols("a b C", nonnegative=True)
    sign_exc = sp.factor(
        (C * (a + b) ** 2 - sp.Rational(1, 2) * (a + b) ** 2)
        - (C * (a - b) ** 2 - sp.Rational(1, 2) * (a + b) * (a - b))
    )
    assert sp.expand(sign_exc - b * (4 * C * a - a - b)) == 0

    # 3. Exact sharpness of C_N^mid = floor(N/2)*ceil(N/2)/N for N = 2..9 via optimal tent
    sharp_constants = []
    for N in range(2, 10):
        a_cnt = N // 2
        b_cnt = (N + 1) // 2
        # Tent rising in a_cnt equal steps of 1/a_cnt to height 1, falling in b_cnt steps of 1/b_cnt to 0
        y = [sp.Rational(k, a_cnt) for k in range(a_cnt + 1)] + [
            sp.Rational(b_cnt - j, b_cnt) for j in range(1, b_cnt + 1)
        ]
        assert y[0] == 0 and y[-1] == 0 and len(y) == N + 1
        num_val = sum(sp.Rational(1, 2) * (y[k - 1] + y[k]) * sp.Abs(y[k] - y[k - 1]) for k in range(1, N + 1))
        den_val = sum((y[k] - y[k - 1]) ** 2 for k in range(1, N + 1))
        ratio = sp.simplify(num_val / den_val)
        expected = sp.Rational(a_cnt * b_cnt, N)
        assert ratio == expected
        sharp_constants.append(str(ratio))

    return {
        "C_mid_N3": sharp_constants[1],
        "C_mid_N5": sharp_constants[3],
        "C_mid_N6": sharp_constants[4],
        "C_mid_N9": sharp_constants[7],
    }


def main() -> None:
    ast_res = assert_zero_float_ast()
    s2 = verify_section2_carleman_pade()
    s3 = verify_section3_hardy_gram()
    s4 = verify_section4_copson_dual()
    s5 = verify_section5_hilbert_matrix()
    s6 = verify_section6_opial_identities()
    print("AST_AUDIT:", ast_res)
    print("SEC2_CARLEMAN_PADE:", s2)
    print("SEC3_HARDY_GRAM:", s3)
    print("SEC4_COPSON_DUAL:", s4)
    print("SEC5_HILBERT_MATRIX:", s5)
    print("SEC6_OPIAL_SHARP:", s6)
    print("ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
