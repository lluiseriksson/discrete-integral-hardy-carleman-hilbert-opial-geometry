# Exact Discrete-to-Integral Inequality Geometry

Machine-checked formal verification (**26/26 standalone zero-Mathlib Lean 4.36.0 theorems**, `-DwarningAsError=true`, `0 sorry`, core/zero axioms only) and **AST-audited zero-float SymPy** suite accompanying the manuscript:

> **Exact Discrete-to-Integral Inequality Geometry: Carleman–Redheffer Padé Refinements, Finite-$N$ Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur–Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities**
> Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Five Main Results

1. **Carleman–Redheffer Exact Finite-$N$ Deficit & Sharp $O(x^{-3})/O(x^{-4})$ Continued-Fraction Padé Envelope (Theorem 2.1):**
   Exact finite-$N$ Carleman–Redheffer deficit identity with weights $c_k = k(1+1/k)^k$, paired with the two-sided rational continued-fraction envelope
   $$e\frac{144x^2 + 60x - 5}{144x^2 + 132x - 5} < \left(1 + \frac{1}{x}\right)^x < e\frac{12x + 5}{12x + 11} < e\frac{2x + 1}{2x + 2} \qquad (x \ge 1),$$
   strictly improving Yang–Xie's $O(x^{-2})$ upper weight to $O(x^{-3})$ and establishing a complementary $O(x^{-4})$ lower bound via all-positive shifted second-derivative polynomials.

2. **Exact Finite-$N$ Discrete Hardy $L^2$ Deficit Identity, Forward Wallis Rigidity, & Dual Hardy–Copson Tridiagonal-Inverse Gram Matrices (Theorem 3.1):**
   Exact finite-$N$ Hardy deficit identity
   $$4\sum_{n=1}^N a_n^2 - \sum_{n=1}^N t_n^2 = 2N t_N^2 + \sum_{n=1}^N \frac{t_n^2}{2n-1} + \sum_{n=2}^N 2(n-1)(2n-1)\left(t_{n-1} - \frac{2n}{2n-1}t_n\right)^2,$$
   yielding the strengthened Hardy inequality with exact forward Wallis equality rigidity, exact integer tridiagonal inverses for both $A^{(N)} = C_N^T C_N$ ($[(A^{(N)})^{-1}]_{kk} = 2k^2 - 2k + 1$, off-diagonal $-k^2$) and $B^{(N)} = C_N C_N^T$ ($B^{(N)}_{mn} = 1/\max(m,n)$), exact common inverse trace $N(2N^2+1)/3$, and the unconditional non-asymptotic spectral sandwich
   $$4 - \frac{4H_N^{(3/2)} - H_N^{(2)}}{H_N} \le \lambda_{\max}(A^{(N)}) = \lambda_{\max}(B^{(N)}) \le 4 - \frac{2}{N}.$$

3. **Exact Finite-$N$ Discrete Copson Dual $L^2$ Deficit Identity & Reciprocal Wallis Rigidity (Theorem 4.1):**
   Exact finite-$N$ Copson deficit identity ($T_k = \sum_{n=k}^N b_n/n$, $T_{N+1}=0$)
   $$4\sum_{k=1}^N b_k^2 - \sum_{k=1}^N T_k^2 = \frac{8N^3}{2N+1}T_N^2 + \sum_{k=1}^N \frac{T_k^2}{2k+1} + \sum_{k=1}^{N-1} 2k(2k+1)\left(T_{k+1} - \frac{2k}{2k+1}T_k\right)^2,$$
   with exact equality in the strengthened Copson inequality attained for every $N \ge 1$ by the reciprocal Wallis sequence $T_k \propto (2k-2)!!/(2k-1)!!$.

4. **Hilbert Matrix Schur–Midpoint Convexity Ceiling, Partial-Fraction Inverse Sum Law $\mathbf{1}^T(H^{(N)})^{-1}\mathbf{1}=N^2$, Cauchy Determinant Step & Conditioning (Theorem 5.1):**
   Strict convexity of $f_c(t) = (t+c)^{-1}t^{-1/2}$ ($f_c''(t) = (3c^2 + 10ct + 15t^2)/(4 t^{5/2}(c+t)^3) > 0$) gives a three-line midpoint proof of the non-asymptotic ceiling $\lambda_{\max}(H^{(N)}) < \pi - 2\arctan((2N)^{-1/2})$, paired with the partial-fraction proof of $\mathbf{1}^T(H^{(N)})^{-1}\mathbf{1} = N^2$, exact Cauchy determinant step $\det H^{(N+1)}/\det H^{(N)} = ((2N+1)\binom{2N}{N}^2)^{-1}$, and diagonal conditioning lower bound $\kappa_2(H^{(N)}) \ge \max_k [(H^{(N)})^{-1}]_{kk}$.

5. **Quantitative Continuous & Discrete Opial–Beesack–Lasota Exact SOS Deficits & Sharp Even/Odd Two-Endpoint Midpoint Law (Theorem 6.1):**
   Exact 1-endpoint right/left/midpoint SOS deficit identities for all $N \ge 1$ and the sharp two-endpoint symmetric midpoint Opial inequality for **every** $N \ge 2$ (both even and odd):
   $$\sum_{k=1}^N \frac{|x_{k-1}| + |x_k|}{2}\,|x_k - x_{k-1}| \le \frac{\lfloor N/2\rfloor\lceil N/2\rceil}{N}\sum_{k=1}^N (x_k - x_{k-1})^2 \qquad (x_0 = x_N = 0),$$
   proved via a five-step exact nonnegative decomposition (edgewise sign-flip reduction, rising/falling variation balance $P = Q$, monotone-variation domination, subset Cauchy–Schwarz, and combinatorial AM–GM balance), machine-checked in full generality for arbitrary $N \ge 2$ in Lean 4.36.0.

## Verification

```bash
# Exact zero-float SymPy verification (AST-audited) & pytest
python scripts/verify_zero_float.py
pytest -v tests/test_inequality_geometry.py

# Standalone zero-Mathlib Lean 4.36.0 build & 26/26 axiom audit
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

- Code and Lean 4 formalization: **MIT License** (`LICENSE`).
- Manuscript (`paper/main.tex`): **CC-BY-4.0**.
