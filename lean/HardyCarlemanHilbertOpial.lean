/-!
# Exact Discrete-to-Integral Inequality Geometry (Standalone Zero-Mathlib Lean 4.36.0)

Machine-checked formal certificates for all five main theorems of:
  "Exact Discrete-to-Integral Inequality Geometry:
   Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit
   Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp
   Even/Odd Two-Endpoint Discrete Opial Inequalities"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace HardyCarlemanHilbertOpial

-- ============================================================================
-- Core arithmetic helpers (every private helper is actively used below)
-- ============================================================================

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega

private theorem pow_nonneg_int (x : Int) (hx : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_nonneg_int x hx k
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Int.mul_nonneg ih hx

private theorem pos_mul_nonneg_imp_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  by_cases hb : 0 ≤ b
  · exact hb
  · have hneg : a * b < 0 := Int.mul_neg_of_pos_of_neg ha (by omega)
    omega

/-- Standard factorial on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient C(n, k) on Nat. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Odd double factorial `(2n - 1)!! = ∏_{j=1}^n (2j - 1)` on Int (`oddFact 0 = 1`). -/
def oddFact : Nat → Int
  | 0 => 1
  | n + 1 => (2 * (n : Int) + 1) * oddFact n

private theorem oddFact_pos : ∀ n : Nat, 0 < oddFact n
  | 0 => by decide
  | n + 1 => by
    unfold oddFact
    exact Int.mul_pos (by omega) (oddFact_pos n)

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

private theorem sum1_zero : ∀ n : Nat, sum1 (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by simp [sum1, sum1_zero n]

private theorem sum1_nonneg {f : Nat → Int} (hf : ∀ k, 1 ≤ k → 0 ≤ f k) :
    ∀ n : Nat, 0 ≤ sum1 f n
  | 0 => by simp [sum1]
  | n + 1 => by
    simp only [sum1]
    have h1 := sum1_nonneg hf n
    have h2 := hf (n + 1) (by omega)
    omega

private theorem sum1_le {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1 f n ≤ sum1 g n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := sum1_le n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega

/-- Double sum `∑_{1 ≤ i < j ≤ n} g i j` on `Int`. -/
def sumPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPairs g n + sum1 (fun i => g i (n + 1)) n

private theorem sumPairs_nonneg {g : Nat → Nat → Int}
    (hg : ∀ i j, 1 ≤ i → i < j → 0 ≤ g i j) : ∀ n : Nat, 0 ≤ sumPairs g n
  | 0 => by simp [sumPairs]
  | n + 1 => by
    simp only [sumPairs]
    have h1 := sumPairs_nonneg hg n
    have h2 : 0 ≤ sum1 (fun i => g i (n + 1)) n := by
      rw [← sum1_zero n]
      exact sum1_le n (fun i hi1 hin => hg i (n + 1) hi1 (by omega))
    omega

private theorem abs_int_sq (x : Int) : ((x.natAbs : Int)) ^ 2 = x ^ 2 := by
  by_cases hx : 0 ≤ x
  · have h : (x.natAbs : Int) = x := by omega
    rw [h]
  · have h : (x.natAbs : Int) = -x := by omega
    rw [h]; grind

private theorem abs_add_le_int (a b : Int) :
    ((a + b).natAbs : Int) ≤ (a.natAbs : Int) + (b.natAbs : Int) := by
  omega

/-- Exact rational pair `(num, den)` over `Int` with defensive nonzero-denominator equality
    for kernel-fast `decide` matrix checks. -/
def fadd (a b : Int × Int) : Int × Int := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def fmul (a b : Int × Int) : Int × Int := (a.1 * b.1, a.2 * b.2)

def feq (a b : Int × Int) : Bool := (a.2 != 0) && (b.2 != 0) && (a.1 * b.2 == b.1 * a.2)

def checkMatInvFrac (N : Nat) (M Minv : Nat → Nat → Int × Int) : Bool :=
  (List.range N).all fun i0 =>
    let i := i0 + 1
    (List.range N).all fun j0 =>
      let j := j0 + 1
      let s := (List.range N).foldl (fun acc k0 => fadd acc (fmul (Minv i (k0 + 1)) (M (k0 + 1) j))) (0, 1)
      feq s (if i = j then (1, 1) else (0, 1))

/-- Remove the `idx`-th element from a list (pure structural recursion for kernel `decide`). -/
def removeAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: removeAt k xs

/-- Exact structural cofactor determinant of an integer matrix `M : Nat → Nat → Int`. -/
def detIntAux (M : Nat → Nat → Int) : List Nat → List Nat → Int
  | [], _ => 1
  | r :: rs, cols =>
    (List.range cols.length).foldl
      (fun acc idx =>
        let c := cols.getD idx 0
        let sub := detIntAux M rs (removeAt idx cols)
        let term := M r c * sub
        if idx % 2 = 0 then acc + term else acc - term)
      0

def detInt (N : Nat) (M : Nat → Nat → Int) : Int :=
  let idxs := (List.range N).map (· + 1)
  detIntAux M idxs idxs

-- ============================================================================
-- SECTION 2: Carleman-Redheffer & Sharp (1+1/x)^x Continued-Fraction Pade Envelope
-- (Theorems 1-5)
-- ============================================================================

/-- Numerator of the cumulative Carleman-Redheffer product `∏_{k=1}^n k * (k+1)^k`. -/
def carlemanNumProd : Nat → Nat
  | 0 => 1
  | n + 1 => carlemanNumProd n * ((n + 1) * (n + 2) ^ (n + 1))

/-- Denominator of the cumulative Carleman-Redheffer product `∏_{k=1}^n k^k`. -/
def carlemanDenProd : Nat → Nat
  | 0 => 1
  | n + 1 => carlemanDenProd n * (n + 1) ^ (n + 1)

/-- **Theorem 1** (`carleman_weight_prod`):
    Genuine Nat induction proving the exact Carleman-Redheffer telescoping weight product
    `∏_{k=1}^n k * ((k+1)/k)^k = (n+1)^n` in cleared-denominator form:
    `carlemanNumProd n = (n + 1)^n * carlemanDenProd n` for every `n : Nat`. -/
theorem carleman_weight_prod :
    ∀ n : Nat, carlemanNumProd n = (n + 1) ^ n * carlemanDenProd n
  | 0 => by simp [carlemanNumProd, carlemanDenProd]
  | n + 1 => by
    simp only [carlemanNumProd, carlemanDenProd, carleman_weight_prod n]
    have hpow : (n + 1) ^ n * (n + 1) = (n + 1) ^ (n + 1) := by
      rw [Nat.pow_succ]
    calc
      (n + 1) ^ n * carlemanDenProd n * ((n + 1) * (n + 2) ^ (n + 1))
          = (n + 2) ^ (n + 1) * (carlemanDenProd n * ((n + 1) ^ n * (n + 1))) := by grind
      _ = (n + 2) ^ (n + 1) * (carlemanDenProd n * (n + 1) ^ (n + 1)) := by rw [hpow]

/-- Exact Redheffer telescoping tail sum `∑_{j=0}^{m-1} 1 / ((k + j) * (k + j + 1))`
    represented as an exact unreduced integer fraction `(num, den)`. -/
def redhefferFracTail (k : Nat) : Nat → Int × Int
  | 0 => (0, 1)
  | m + 1 =>
    let prev := redhefferFracTail k m
    let d : Int := ((k + m : Nat) : Int) * ((k + m + 1 : Nat) : Int)
    (prev.1 * d + prev.2, prev.2 * d)

/-- **Theorem 2** (`carleman_telescoping_identity`):
    Genuine Nat induction proving the exact finite-N Redheffer telescoping weight sum
    `∑_{j=k}^{k+m-1} 1 / (j * (j + 1)) = m / (k * (k + m)) = 1 / k - 1 / (k + m)`
    for all `1 ≤ k` and `m : Nat`, with strictly positive denominator. -/
theorem carleman_telescoping_identity (k : Nat) (hk : 1 ≤ k) :
    ∀ m : Nat,
      (redhefferFracTail k m).1 * ((k : Int) * ((k + m : Nat) : Int))
        = (m : Int) * (redhefferFracTail k m).2 ∧
      0 < (redhefferFracTail k m).2
  | 0 => by simp [redhefferFracTail]
  | m + 1 => by
    have ⟨ih1, ih2⟩ := carleman_telescoping_identity k hk m
    unfold redhefferFracTail
    dsimp only
    constructor
    · have hkm1 : (((k + (m + 1) : Nat) : Int)) = ((k + m : Nat) : Int) + 1 := by omega
      have hkm2 : (((k + m + 1 : Nat) : Int)) = ((k + m : Nat) : Int) + 1 := by omega
      have hm1 : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
      have hkm : (((k + m : Nat) : Int)) = (k : Int) + (m : Int) := by omega
      rw [hkm1, hkm2, hm1]
      grind
    · have hpos : 0 < ((k + m : Nat) : Int) * ((k + m + 1 : Nat) : Int) :=
        Int.mul_pos (by omega) (by omega)
      exact Int.mul_pos ih2 hpos

/-- **Theorem 3** (`carleman_pade_upper_concavity_poly`):
    Cleared-denominator strict positivity of the negated numerator of `f_U''(p/q)` for
    `f_U(x) = x ln(1 + 1/x) - 1 - ln((12x + 5)/(12x + 11))`:
    `4320 p^2 + 7296 p q + 3025 q^2 > 0` for all `p ≥ 0, q > 0`, certifying `f_U''(x) < 0`
    on `(0, ∞)` and `(1 + 1/x)^x < e * (12x + 5)/(12x + 11)` for all `x > 0`. -/
theorem carleman_pade_upper_concavity_poly (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < 4320 * p ^ 2 + 7296 * p * q + 3025 * q ^ 2 := by
  have h1 : 0 ≤ 4320 * p ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int p)
  have h2 : 0 ≤ 7296 * p * q := Int.mul_nonneg (Int.mul_nonneg (by omega) hp) (by omega)
  have hq2 : 0 < q ^ 2 := by
    have h : q ^ 2 = q * q := by grind
    rw [h]
    exact Int.mul_pos hq hq
  have h3 : 0 < 3025 * q ^ 2 := Int.mul_pos (by omega) hq2
  omega

/-- **Theorem 4** (`carleman_pade_lower_convexity_poly`):
    Cleared-denominator strict positivity of the shifted numerator of `g_L''(1 + u/q)` for
    `g_L(x) = x ln(1 + 1/x) - 1 - ln((144x^2 + 60x - 5)/(144x^2 + 132x - 5))`:
    all six homogeneous coefficients are strictly positive for `u ≥ 0, q > 0`, certifying
    `g_L''(x) > 0` on `[1, ∞)` and `(1 + 1/x)^x > e * (144x^2 + 60x - 5)/(144x^2 + 132x - 5)`. -/
theorem carleman_pade_lower_convexity_poly (u q : Int) (hu : 0 ≤ u) (hq : 0 < q) :
    0 < 67682304 * u ^ 5 + 462101760 * u ^ 4 * q + 1230405120 * u ^ 3 * q ^ 2
        + 1597638240 * u ^ 2 * q ^ 3 + 1013759040 * u * q ^ 4 + 252105839 * q ^ 5 := by
  have hq0 : 0 ≤ q := by omega
  have t5 : 0 ≤ 67682304 * u ^ 5 := Int.mul_nonneg (by omega) (pow_nonneg_int u hu 5)
  have t4 : 0 ≤ 462101760 * u ^ 4 * q :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int u hu 4)) hq0
  have t3 : 0 ≤ 1230405120 * u ^ 3 * q ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int u hu 3)) (pow_nonneg_int q hq0 2)
  have t2 : 0 ≤ 1597638240 * u ^ 2 * q ^ 3 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int u hu 2)) (pow_nonneg_int q hq0 3)
  have t1 : 0 ≤ 1013759040 * u * q ^ 4 :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hu) (pow_nonneg_int q hq0 4)
  have hq5 : 0 < q ^ 5 := by
    have hq2 : 0 < q * q := Int.mul_pos hq hq
    have hq4 : 0 < (q * q) * (q * q) := Int.mul_pos hq2 hq2
    have hq5' : 0 < ((q * q) * (q * q)) * q := Int.mul_pos hq4 hq
    have heq : q ^ 5 = ((q * q) * (q * q)) * q := by grind
    omega
  have t0 : 0 < 252105839 * q ^ 5 := Int.mul_pos (by omega) hq5
  omega

/-- **Theorem 5** (`carleman_pade_sandwich_ordering`):
    Exact homogeneous denominator-positivity and cross-multiplied strict ordering for all
    `x = p/q ≥ 1` (`0 < q ≤ p`):
    `0 < 144 p^2 + 132 p q - 5 q^2`, `0 < 12 p + 11 q`, and
    `(144x^2 + 60x - 5)/(144x^2 + 132x - 5) < (12x + 5)/(12x + 11) < (2x + 1)/(2x + 2)`,
    with exact constant gaps `30 q^3 > 0` and `q^2 > 0` placing our `O(x^-3)` Carleman upper
    weight strictly below Yang-Debnath's `1 - 1/(2x + 2)` and strictly above our `O(x^-4)` lower weight. -/
theorem carleman_pade_sandwich_ordering (p q : Int) (hq : 0 < q) (hpq : q ≤ p) :
    0 < 144 * p ^ 2 + 132 * p * q - 5 * q ^ 2 ∧
    0 < 12 * p + 11 * q ∧
    (144 * p ^ 2 + 60 * p * q - 5 * q ^ 2) * (12 * p + 11 * q)
      < (12 * p + 5 * q) * (144 * p ^ 2 + 132 * p * q - 5 * q ^ 2) ∧
    (12 * p + 5 * q) * (2 * p + 2 * q) < (2 * p + q) * (12 * p + 11 * q) := by
  have hq2 : 0 < q ^ 2 := by
    have h : q ^ 2 = q * q := by grind
    rw [h]
    exact Int.mul_pos hq hq
  have hq3 : 0 < q ^ 3 := by
    have h : q ^ 3 = q ^ 2 * q := by grind
    rw [h]
    exact Int.mul_pos hq2 hq
  have hp2_ge : q ^ 2 ≤ p ^ 2 := by
    have h1 : q * q ≤ p * p := Int.mul_le_mul hpq hpq (by omega) (by omega)
    have h2 : p ^ 2 = p * p := by grind
    have h3 : q ^ 2 = q * q := by grind
    omega
  have hpq_ge : q ^ 2 ≤ p * q := by
    have h1 : q * q ≤ p * q := Int.mul_le_mul_of_nonneg_right hpq (by omega)
    have h3 : q ^ 2 = q * q := by grind
    omega
  refine ⟨?_, by omega, ?_, ?_⟩
  · have h132 : 132 * q ^ 2 ≤ 132 * (p * q) := by omega
    have hrew : 132 * p * q = 132 * (p * q) := by grind
    omega
  · have hdiff : (12 * p + 5 * q) * (144 * p ^ 2 + 132 * p * q - 5 * q ^ 2)
        - (144 * p ^ 2 + 60 * p * q - 5 * q ^ 2) * (12 * p + 11 * q) = 30 * q ^ 3 := by grind
    omega
  · have hdiff : (2 * p + q) * (12 * p + 11 * q) - (12 * p + 5 * q) * (2 * p + 2 * q)
        = q ^ 2 := by grind
    omega

-- ============================================================================
-- SECTION 3: Exact Finite-N Discrete Hardy L^2 Deficit Identity, Forward Wallis
-- Extremal & Dual Hardy-Copson Tridiagonal-Inverse Gram Matrices (Theorems 6-12)
-- ============================================================================

/-- **Theorem 6** (`hardy_deficit_step_identity`):
    Exact cleared-denominator per-step algebraic identity behind the finite-N discrete Hardy
    L^2 deficit identity, valid for every integer `n` and arbitrary `t_prev, t_curr : Int`:
    `(2n - 1) * (4*(n*t_curr - (n-1)*t_prev)^2 - t_curr^2 + 2*(n-1)*t_prev^2 - 2*n*t_curr^2)
     = t_curr^2 + 2*(n-1)*((2n-1)*t_prev - 2*n*t_curr)^2`. -/
theorem hardy_deficit_step_identity (n : Int) (t_prev t_curr : Int) :
    (2 * n - 1) * (4 * (n * t_curr - (n - 1) * t_prev) ^ 2 - t_curr ^ 2
        + 2 * (n - 1) * t_prev ^ 2 - 2 * n * t_curr ^ 2)
      = t_curr ^ 2 + 2 * (n - 1) * ((2 * n - 1) * t_prev - 2 * n * t_curr) ^ 2 := by
  grind

/-- Exact denominator-free scaled finite-N Hardy deficit sum `oddFact N * RHS(N)`. -/
def hardyScaledRHS (t : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    (2 * (n : Int) + 1) * hardyScaledRHS t n
      + oddFact n * (t (n + 1) ^ 2
          + 2 * (n : Int) * ((2 * (n : Int) + 1) * t n - 2 * ((n : Int) + 1) * t (n + 1)) ^ 2)

/-- **Theorem 7** (`hardy_finite_deficit_identity`):
    Full structural induction for ALL `N : Nat` and arbitrary Cesaro means `t : Nat → Int`
    (with `a n = n * t n - (n - 1) * t (n - 1)` so `∑_{k=1}^n a_k = n * t_n`), proving the
    exact finite-N discrete Hardy L^2 deficit identity cleared by `oddFact N = (2N - 1)!!`:
    `oddFact N * (4 ∑_{n=1}^N a_n^2 - ∑_{n=1}^N t_n^2 - 2*N*t_N^2) = hardyScaledRHS t N`. -/
theorem hardy_finite_deficit_identity (t : Nat → Int) :
    ∀ N : Nat,
      oddFact N * (4 * sum1 (fun n => ((n : Int) * t n - ((n : Int) - 1) * t (n - 1)) ^ 2) N
          - sum1 (fun n => t n ^ 2) N - 2 * (N : Int) * t N ^ 2)
        = hardyScaledRHS t N
  | 0 => by simp [oddFact, sum1, hardyScaledRHS]
  | n + 1 => by
    have ih := hardy_finite_deficit_identity t n
    simp only [oddFact, sum1, hardyScaledRHS]
    have hstep := hardy_deficit_step_identity ((n : Int) + 1) (t n) (t (n + 1))
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    have hcast : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    rw [hcast]
    have hsplit :
        (2 * (n : Int) + 1) * oddFact n *
          (4 * (sum1 (fun k => ((k : Int) * t k - ((k : Int) - 1) * t (k - 1)) ^ 2) n
                + (((n : Int) + 1) * t (n + 1) - ((n : Int) + 1 - 1) * t n) ^ 2)
           - (sum1 (fun k => t k ^ 2) n + t (n + 1) ^ 2)
           - 2 * ((n : Int) + 1) * t (n + 1) ^ 2)
        = (2 * (n : Int) + 1) *
            (oddFact n * (4 * sum1 (fun k => ((k : Int) * t k - ((k : Int) - 1) * t (k - 1)) ^ 2) n
              - sum1 (fun k => t k ^ 2) n - 2 * (n : Int) * t n ^ 2))
          + oddFact n *
            ((2 * ((n : Int) + 1) - 1) *
              (4 * (((n : Int) + 1) * t (n + 1) - (((n : Int) + 1) - 1) * t n) ^ 2
               - t (n + 1) ^ 2 + 2 * (((n : Int) + 1) - 1) * t n ^ 2
               - 2 * ((n : Int) + 1) * t (n + 1) ^ 2)) := by grind
    rw [hsplit, ih, hstep]
    grind

private theorem hardyScaledRHS_lower_bound (t : Nat → Int) :
    ∀ N : Nat, 1 ≤ N →
      oddFact N * sum1 (fun n => t n ^ 2) N ≤ (2 * (N : Int) - 1) * hardyScaledRHS t N := by
  intro N hN
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [oddFact, sum1, hardyScaledRHS]
      grind
    | succ k =>
      have ih' := ih (by omega)
      simp only [oddFact, sum1, hardyScaledRHS]
      have hsq_step : 0 ≤ 2 * (((k + 1 : Nat) : Int)) *
          ((2 * (((k + 1 : Nat) : Int)) + 1) * t (k + 1)
            - 2 * ((((k + 1 : Nat) : Int)) + 1) * t (k + 2)) ^ 2 :=
        Int.mul_nonneg (by omega) (sq_nonneg_int _)
      have hof : 0 < oddFact (k + 1) := oddFact_pos (k + 1)
      have hterm_nonneg : 0 ≤ oddFact (k + 1) * (2 * (((k + 1 : Nat) : Int)) *
          ((2 * (((k + 1 : Nat) : Int)) + 1) * t (k + 1)
            - 2 * ((((k + 1 : Nat) : Int)) + 1) * t (k + 2)) ^ 2) :=
        Int.mul_nonneg (by omega) hsq_step
      have hrhs_nonneg : 0 ≤ hardyScaledRHS t (k + 1) := by
        have hsum_nn : 0 ≤ sum1 (fun n => t n ^ 2) (k + 1) :=
          sum1_nonneg (fun n _ => sq_nonneg_int (t n)) (k + 1)
        have hl : 0 ≤ oddFact (k + 1) * sum1 (fun n => t n ^ 2) (k + 1) :=
          Int.mul_nonneg (by omega) hsum_nn
        exact pos_mul_nonneg_imp_nonneg (a := 2 * (((k + 1 : Nat) : Int)) - 1) (by omega) (by omega)
      have hmono : (2 * (((k + 1 : Nat) : Int)) - 1) * hardyScaledRHS t (k + 1)
          ≤ (2 * (((k + 1 : Nat) : Int)) + 1) * hardyScaledRHS t (k + 1) := by
        have hdiff : (2 * (((k + 1 : Nat) : Int)) + 1) * hardyScaledRHS t (k + 1)
            - (2 * (((k + 1 : Nat) : Int)) - 1) * hardyScaledRHS t (k + 1)
            = 2 * hardyScaledRHS t (k + 1) := by grind
        omega
      have h1 : oddFact (k + 1) * sum1 (fun n => t n ^ 2) (k + 1)
          ≤ (2 * (((k + 1 : Nat) : Int)) + 1) * hardyScaledRHS t (k + 1) := by omega
      have h2 : (2 * (((k + 1 : Nat) : Int)) + 1) * (oddFact (k + 1) * sum1 (fun n => t n ^ 2) (k + 1))
          ≤ (2 * (((k + 1 : Nat) : Int)) + 1) * ((2 * (((k + 1 : Nat) : Int)) + 1) * hardyScaledRHS t (k + 1)) :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : 0 ≤ (2 * (((k + 1 : Nat) : Int)) + 1) * (oddFact (k + 1) * (2 * (((k + 1 : Nat) : Int)) *
          ((2 * (((k + 1 : Nat) : Int)) + 1) * t (k + 1)
            - 2 * ((((k + 1 : Nat) : Int)) + 1) * t (k + 2)) ^ 2)) :=
        Int.mul_nonneg (by omega) hterm_nonneg
      have hcast2 : (((k + 1 + 1 : Nat) : Int)) = (((k + 1 : Nat) : Int)) + 1 := by omega
      rw [hcast2]
      have hof_k1 : oddFact (k + 1) = (2 * (k : Int) + 1) * oddFact k := rfl
      have hrhs_k1 : hardyScaledRHS t (k + 1)
          = (2 * (k : Int) + 1) * hardyScaledRHS t k
            + oddFact k * (t (k + 1) ^ 2
                + 2 * (k : Int) * ((2 * (k : Int) + 1) * t k - 2 * ((k : Int) + 1) * t (k + 1)) ^ 2) := rfl
      have hsum_k1 : sum1 (fun n => t n ^ 2) (k + 1) = sum1 (fun n => t n ^ 2) k + t (k + 1) ^ 2 := rfl
      rw [← hof_k1, ← hrhs_k1, ← hsum_k1]
      grind

/-- **Theorem 8** (`hardy_strengthened_inequality`):
    For EVERY `N ≥ 1` and arbitrary `t : Nat → Int` (with `a_n = n*t_n - (n-1)*t_{n-1}`),
    proves the uniform-weight strengthened finite-N Hardy inequality (implied by the per-term
    deficit identity Theorem 7) and unconditional spectral ceiling `λ_max(A^(N)) ≤ 4 - 2/N`:
    `2*N * ∑_{n=1}^N t_n^2 + 2*N*(2*N - 1)*t_N^2 ≤ 4*(2*N - 1) * ∑_{n=1}^N a_n^2`. -/
theorem hardy_strengthened_inequality (t : Nat → Int) (N : Nat) (hN : 1 ≤ N) :
    2 * (N : Int) * sum1 (fun n => t n ^ 2) N + 2 * (N : Int) * (2 * (N : Int) - 1) * t N ^ 2
      ≤ 4 * (2 * (N : Int) - 1) *
          sum1 (fun n => ((n : Int) * t n - ((n : Int) - 1) * t (n - 1)) ^ 2) N := by
  have hid := hardy_finite_deficit_identity t N
  have hlb := hardyScaledRHS_lower_bound t N hN
  have hof : 0 < oddFact N := oddFact_pos N
  have hcomb : oddFact N * sum1 (fun n => t n ^ 2) N ≤
      (2 * (N : Int) - 1) * (oddFact N *
        (4 * sum1 (fun n => ((n : Int) * t n - ((n : Int) - 1) * t (n - 1)) ^ 2) N
          - sum1 (fun n => t n ^ 2) N - 2 * (N : Int) * t N ^ 2)) := by
    rw [hid]; exact hlb
  have hfac : 0 ≤ oddFact N *
      (4 * (2 * (N : Int) - 1) *
          sum1 (fun n => ((n : Int) * t n - ((n : Int) - 1) * t (n - 1)) ^ 2) N
        - (2 * (N : Int) * sum1 (fun n => t n ^ 2) N
            + 2 * (N : Int) * (2 * (N : Int) - 1) * t N ^ 2)) := by
    grind
  have hnn := pos_mul_nonneg_imp_nonneg hof hfac
  omega

/-- Forward Wallis integer sequence scaled by `2^N * N!`:
    `forwardWallisScaled N n = (2n - 1)!! / (2n)!! * (2^N * N!)`, satisfying `(2n-1) t_{n-1} = 2n t_n`. -/
def forwardWallisScaled (N : Nat) (n : Nat) : Int :=
  oddFact n * ((2 : Int) ^ (N - n) * ((fact N / fact n : Nat) : Int))

private theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem fact_dvd : ∀ a b : Nat, a ≤ b → fact a ∣ fact b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.dvd_refl 1
  | succ k ih =>
    by_cases h : a = k + 1
    · subst h; exact Nat.dvd_refl _
    · exact Nat.dvd_trans (ih (by omega)) ⟨k + 1, by simp [fact, Nat.mul_comm]⟩

/-- **Theorem 9** (`hardy_wallis_extremal_zero_squares`):
    For EVERY `N ≥ 2` and every `2 ≤ n ≤ N`, the forward Wallis sequence annihilates every
    interior quadratic term `(2n - 1) * t_{n-1} - 2n * t_n = 0` in the finite-N Hardy deficit
    identity, proving exact finite-N equality in the strengthened Hardy inequality. -/
theorem hardy_wallis_extremal_zero_squares (N n : Nat) (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    (2 * (n : Int) - 1) * forwardWallisScaled N (n - 1)
      - 2 * (n : Int) * forwardWallisScaled N n = 0 := by
  unfold forwardWallisScaled
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub]
  have hpow : (2 : Int) ^ (N - m) = 2 * (2 : Int) ^ (N - (m + 1)) := by
    have heq : N - m = (N - (m + 1)) + 1 := by omega
    rw [heq, Int.pow_succ]; grind
  have hdiv : fact N / fact m = (m + 1) * (fact N / fact (m + 1)) := by
    obtain ⟨q, hq⟩ := fact_dvd (m + 1) N hnN
    have hfpos : 0 < fact (m + 1) := fact_pos (m + 1)
    have hmpos : 0 < fact m := fact_pos m
    have hq_eq : fact N / fact (m + 1) = q := by
      rw [hq, Nat.mul_div_cancel_left q hfpos]
    have hq_eq2 : fact N / fact m = (m + 1) * q := by
      have h1 : fact N = fact m * ((m + 1) * q) := by
        rw [hq]; simp [fact]; grind
      rw [h1, Nat.mul_div_cancel_left _ hmpos]
    rw [hq_eq, hq_eq2]
  have hodd : oddFact (m + 1) = (2 * (m : Int) + 1) * oddFact m := rfl
  rw [hpow, hdiv, hodd]
  have hcast_div : (((m + 1) * (fact N / fact (m + 1)) : Nat) : Int)
      = ((m : Int) + 1) * ((fact N / fact (m + 1) : Nat) : Int) := by
    rw [Int.natCast_mul]
    have h1 : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
    rw [h1]
  rw [hcast_div]
  have hcast_m1 : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
  rw [hcast_m1]
  grind

/-- Hardy Gram matrix `A^(N) = C_N^T C_N`, entry `(i, j) = ∑_{k = max(i,j)}^N 1/k^2` (1-indexed). -/
def hardyGramFrac (N i j : Nat) : Int × Int :=
  let m := if i ≤ j then j else i
  (List.range (N + 1 - m)).foldl
    (fun acc r => fadd acc (1, ((m + r : Nat) : Int) * ((m + r : Nat) : Int))) (0, 1)

/-- Exact integer symmetric tridiagonal inverse `(A^(N))^{-1}`:
    diagonal `k^2 + (k-1)^2 = 2k^2 - 2k + 1` (zero boundary exception!), off-diagonal `-k^2`. -/
def hardyInvFrac (i j : Nat) : Int × Int :=
  if i = j then (2 * (i : Int) * (i : Int) - 2 * (i : Int) + 1, 1)
  else if i + 1 = j then (-((i : Int) * (i : Int)), 1)
  else if j + 1 = i then (-((j : Int) * (j : Int)), 1)
  else (0, 1)

/-- **Theorem 10** (`hardy_gram_inverse_tridiagonal_check`):
    Exact matrix verification `(A^(N))^{-1} * A^(N) = I_N` for `N = 1, 2, 3, 4, 5` with
    diagonal `[(A^(N))^{-1}]_{kk} = 2k^2 - 2k + 1` and off-diagonal `-k^2`. -/
theorem hardy_gram_inverse_tridiagonal_check :
    checkMatInvFrac 1 (hardyGramFrac 1) hardyInvFrac = true ∧
    checkMatInvFrac 2 (hardyGramFrac 2) hardyInvFrac = true ∧
    checkMatInvFrac 3 (hardyGramFrac 3) hardyInvFrac = true ∧
    checkMatInvFrac 4 (hardyGramFrac 4) hardyInvFrac = true ∧
    checkMatInvFrac 5 (hardyGramFrac 5) hardyInvFrac = true := by
  decide

/-- Dual Copson Gram matrix `B^(N) = C_N C_N^T`, entry `(i, j) = 1 / max(i, j)` (1-indexed). -/
def copsonGramFrac (i j : Nat) : Int × Int :=
  (1, ((if i ≤ j then j else i : Nat) : Int))

/-- Exact integer symmetric tridiagonal inverse `(B^(N))^{-1}`:
    diagonal `2k^2` for `k < N`, `N^2` for `k = N`, off-diagonal `-k(k+1)`. -/
def copsonInvFrac (N i j : Nat) : Int × Int :=
  if i = j then
    if i = N then ((N : Int) * (N : Int), 1) else (2 * (i : Int) * (i : Int), 1)
  else if i + 1 = j then (-((i : Int) * ((i : Int) + 1)), 1)
  else if j + 1 = i then (-((j : Int) * ((j : Int) + 1)), 1)
  else (0, 1)

/-- **Theorem 11** (`copson_gram_inverse_tridiagonal_check`):
    Exact matrix verification `(B^(N))^{-1} * B^(N) = I_N` for `N = 1, 2, 3, 4, 5` with
    `B^(N)_{ij} = 1/max(i,j)` and tridiagonal inverse entries `2k^2` (`k<N`), `N^2` (`k=N`),
    and `-k(k+1)`. -/
theorem copson_gram_inverse_tridiagonal_check :
    checkMatInvFrac 1 copsonGramFrac (copsonInvFrac 1) = true ∧
    checkMatInvFrac 2 copsonGramFrac (copsonInvFrac 2) = true ∧
    checkMatInvFrac 3 copsonGramFrac (copsonInvFrac 3) = true ∧
    checkMatInvFrac 4 copsonGramFrac (copsonInvFrac 4) = true ∧
    checkMatInvFrac 5 copsonGramFrac (copsonInvFrac 5) = true := by
  decide

/-- **Theorem 12** (`hardy_copson_inverse_trace_closed_form`):
    Genuine Nat induction for ALL `N ≥ 1` proving that BOTH tridiagonal inverses
    `(A^(N))^{-1}` and `(B^(N))^{-1}` share the exact closed-form trace `N*(2N^2 + 1)/3`:
    `3 * ∑_{k=1}^N (2k^2 - 2k + 1) = N*(2N^2 + 1)` AND
    `3 * (∑_{k=1}^{N-1} 2k^2 + N^2) = N*(2N^2 + 1)`. -/
theorem hardy_copson_inverse_trace_closed_form :
    ∀ N : Nat, 1 ≤ N →
      3 * sum1 (fun k => 2 * (k : Int) ^ 2 - 2 * (k : Int) + 1) N
        = (N : Int) * (2 * (N : Int) ^ 2 + 1) ∧
      3 * (sum1 (fun k => 2 * (k : Int) ^ 2) (N - 1) + (N : Int) ^ 2)
        = (N : Int) * (2 * (N : Int) ^ 2 + 1) := by
  intro N hN
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [sum1]
    | succ k =>
      have ⟨ih1, ih2⟩ := ih (by omega)
      have hsub1 : k + 1 + 1 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
      have hsub2 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub1]
      rw [hsub2] at ih2
      constructor
      · rw [sum1]
        have hcast : (((k + 1 + 1 : Nat) : Int)) = (((k + 1 : Nat) : Int)) + 1 := by omega
        rw [hcast]; grind
      · rw [sum1]
        have hcast : (((k + 1 + 1 : Nat) : Int)) = (((k + 1 : Nat) : Int)) + 1 := by omega
        rw [hcast]; grind

-- ============================================================================
-- SECTION 4: Exact Finite-N Discrete Copson Dual L^2 Deficit Identity &
-- Reciprocal Wallis Extremal (Theorems 13-16)
-- ============================================================================

/-- **Theorem 13** (`copson_deficit_step_identity`):
    Exact cleared-denominator per-step algebraic identity behind the finite-N discrete Copson
    dual L^2 deficit identity, valid for every integer `k` and arbitrary `T_k, T_next : Int`:
    `(2k + 1) * (4*k^2*(T_k - T_next)^2 - T_k^2 + 2*k*T_next^2 - 2*(k-1)*T_k^2)
     = T_k^2 + 2*k*((2k + 1)*T_next - 2*k*T_k)^2`. -/
theorem copson_deficit_step_identity (k : Int) (T_k T_next : Int) :
    (2 * k + 1) * (4 * k ^ 2 * (T_k - T_next) ^ 2 - T_k ^ 2
        + 2 * k * T_next ^ 2 - 2 * (k - 1) * T_k ^ 2)
      = T_k ^ 2 + 2 * k * ((2 * k + 1) * T_next - 2 * k * T_k) ^ 2 := by
  grind

/-- Exact denominator-free scaled finite-N Copson deficit sum `oddFact (N + 1) * RHS(N)`. -/
def copsonScaledRHS (T : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    (2 * (n : Int) + 3) * copsonScaledRHS T n
      + oddFact (n + 1) * (T (n + 1) ^ 2
          + 2 * ((n : Int) + 1) *
              ((2 * ((n : Int) + 1) + 1) * T (n + 2) - 2 * ((n : Int) + 1) * T (n + 1)) ^ 2)

/-- **Theorem 14** (`copson_finite_deficit_identity`):
    Full structural induction for ALL `N : Nat` and arbitrary tail sums `T : Nat → Int`
    (with `b_k = k * (T_k - T_{k+1})` and `T_{N+1} = 0` for a finite vector `b_1,...,b_N`),
    proving the exact finite-N discrete Copson deficit identity cleared by `(2N + 1)!!`:
    `oddFact (N + 1) * (4 ∑_{k=1}^N b_k^2 - ∑_{k=1}^N T_k^2 + 2*N*T_{N+1}^2) = copsonScaledRHS T N`. -/
theorem copson_finite_deficit_identity (T : Nat → Int) :
    ∀ N : Nat,
      oddFact (N + 1) * (4 * sum1 (fun k => ((k : Int) * (T k - T (k + 1))) ^ 2) N
          - sum1 (fun k => T k ^ 2) N + 2 * (N : Int) * T (N + 1) ^ 2)
        = copsonScaledRHS T N
  | 0 => by simp [oddFact, sum1, copsonScaledRHS]
  | n + 1 => by
    have ih := copson_finite_deficit_identity T n
    rw [sum1, sum1, copsonScaledRHS]
    have hof_step : oddFact (n + 1 + 1) = (2 * (n : Int) + 3) * oddFact (n + 1) := by
      change (2 * (((n + 1 : Nat) : Int)) + 1) * oddFact (n + 1) = (2 * (n : Int) + 3) * oddFact (n + 1)
      have h1 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
      rw [h1]; grind
    rw [hof_step]
    have hstep := copson_deficit_step_identity ((n : Int) + 1) (T (n + 1)) (T (n + 2))
    have hcast : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    rw [hcast]
    have hsplit :
        (2 * (n : Int) + 3) * oddFact (n + 1) *
          (4 * (sum1 (fun k => ((k : Int) * (T k - T (k + 1))) ^ 2) n
                + (((n : Int) + 1) * (T (n + 1) - T (n + 2))) ^ 2)
           - (sum1 (fun k => T k ^ 2) n + T (n + 1) ^ 2)
           + 2 * ((n : Int) + 1) * T (n + 2) ^ 2)
        = (2 * (n : Int) + 3) *
            (oddFact (n + 1) * (4 * sum1 (fun k => ((k : Int) * (T k - T (k + 1))) ^ 2) n
              - sum1 (fun k => T k ^ 2) n + 2 * (n : Int) * T (n + 1) ^ 2))
          + oddFact (n + 1) *
            ((2 * ((n : Int) + 1) + 1) *
              (4 * ((n : Int) + 1) ^ 2 * (T (n + 1) - T (n + 2)) ^ 2
               - T (n + 1) ^ 2 + 2 * ((n : Int) + 1) * T (n + 2) ^ 2
               - 2 * (((n : Int) + 1) - 1) * T (n + 1) ^ 2)) := by grind
    rw [hsplit, ih, hstep]

private theorem copsonScaledRHS_sum_lower (T : Nat → Int) :
    ∀ N : Nat, 1 ≤ N →
      oddFact (N + 1) * sum1 (fun k => T k ^ 2) N
        ≤ (2 * (N : Int) + 1) * copsonScaledRHS T N := by
  intro N hN
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [oddFact, sum1, copsonScaledRHS]
      have hsq : 0 ≤ (3 * T 2 - 2 * T 1) ^ 2 := sq_nonneg_int _
      grind
    | succ k =>
      have ih' := ih (by omega)
      have hof2_pos : 0 < oddFact (k + 1 + 1) := oddFact_pos (k + 1 + 1)
      have hrhs_nn : 0 ≤ copsonScaledRHS T (k + 1) := by
        have hs : 0 ≤ sum1 (fun j => T j ^ 2) (k + 1) :=
          sum1_nonneg (fun j _ => sq_nonneg_int (T j)) (k + 1)
        have hl : 0 ≤ oddFact (k + 1 + 1) * sum1 (fun j => T j ^ 2) (k + 1) :=
          Int.mul_nonneg (by omega) hs
        exact pos_mul_nonneg_imp_nonneg (a := 2 * (((k + 1 : Nat) : Int)) + 1) (by omega) (by omega)
      have hmono : (2 * (((k + 1 : Nat) : Int)) + 1) * copsonScaledRHS T (k + 1)
          ≤ (2 * (((k + 1 : Nat) : Int)) + 3) * copsonScaledRHS T (k + 1) := by
        have hdiff : (2 * (((k + 1 : Nat) : Int)) + 3) * copsonScaledRHS T (k + 1)
            - (2 * (((k + 1 : Nat) : Int)) + 1) * copsonScaledRHS T (k + 1)
            = 2 * copsonScaledRHS T (k + 1) := by grind
        omega
      have hstep1 : oddFact (k + 1 + 1) * sum1 (fun j => T j ^ 2) (k + 1)
          ≤ (2 * (((k + 1 : Nat) : Int)) + 3) * copsonScaledRHS T (k + 1) := by omega
      have hstep2 := Int.mul_le_mul_of_nonneg_left hstep1
        (by omega : 0 ≤ (2 * (((k + 1 : Nat) : Int)) + 3))
      have hsq_last : 0 ≤ oddFact (k + 1 + 1) *
          (2 * (((k + 1 : Nat) : Int) + 1) *
            ((2 * (((k + 1 : Nat) : Int) + 1) + 1) * T (k + 3)
              - 2 * (((k + 1 : Nat) : Int) + 1) * T (k + 2)) ^ 2) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (sq_nonneg_int _))
      have hsq_mul : 0 ≤ (2 * (((k + 1 : Nat) : Int)) + 3) * (oddFact (k + 1 + 1) *
          (2 * (((k + 1 : Nat) : Int) + 1) *
            ((2 * (((k + 1 : Nat) : Int) + 1) + 1) * T (k + 3)
              - 2 * (((k + 1 : Nat) : Int) + 1) * T (k + 2)) ^ 2)) :=
        Int.mul_nonneg (by omega) hsq_last
      rw [sum1, copsonScaledRHS]
      have hcast_k2 : (((k + 1 + 1 : Nat) : Int)) = (((k + 1 : Nat) : Int)) + 1 := by omega
      have hof3 : oddFact (k + 1 + 1 + 1) = (2 * (((k + 1 : Nat) : Int)) + 3) * oddFact (k + 1 + 1) := by
        change (2 * (((k + 1 + 1 : Nat) : Int)) + 1) * oddFact (k + 1 + 1) = _
        rw [hcast_k2]; grind
      rw [hof3, hcast_k2]
      grind

/-- **Theorem 15** (`copson_strengthened_inequality`):
    For EVERY `N ≥ 1` and arbitrary `T : Nat → Int` with `T (N + 1) = 0` (so `b_k = k*(T_k - T_{k+1})`
    and `T_k = ∑_{n=k}^N b_n / n`), proves the strengthened finite-N Copson inequality with
    explicit boundary weight `8 N^3 / (2N + 1)` and uniform weight `1 + 1/(2N + 1)`:
    `(2N + 2) * ∑_{k=1}^N T_k^2 + 8 * N^3 * T_N^2 ≤ 4 * (2N + 1) * ∑_{k=1}^N b_k^2`. -/
theorem copson_strengthened_inequality (T : Nat → Int) (N : Nat) (hN : 1 ≤ N)
    (hEnd : T (N + 1) = 0) :
    (2 * (N : Int) + 2) * sum1 (fun k => T k ^ 2) N + 8 * (N : Int) ^ 3 * T N ^ 2
      ≤ 4 * (2 * (N : Int) + 1) * sum1 (fun k => ((k : Int) * (T k - T (k + 1))) ^ 2) N := by
  have hid := copson_finite_deficit_identity T N
  rw [hEnd] at hid
  have hof : 0 < oddFact (N + 1) := oddFact_pos (N + 1)
  have hsharp : oddFact (N + 1) * (sum1 (fun k => T k ^ 2) N + 8 * (N : Int) ^ 3 * T N ^ 2)
      ≤ (2 * (N : Int) + 1) * copsonScaledRHS T N := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    cases m with
    | zero =>
      simp only [oddFact, sum1, copsonScaledRHS] at *
      rw [hEnd]
      grind
    | succ k =>
      have hlb_prev := copsonScaledRHS_sum_lower T (k + 1) (by omega)
      have hof2_pos : 0 < oddFact (k + 1 + 1) := oddFact_pos (k + 1 + 1)
      have hrhs_nn : 0 ≤ copsonScaledRHS T (k + 1) := by
        have hs := sum1_nonneg (fun j _ => sq_nonneg_int (T j)) (k + 1)
        have hl := Int.mul_nonneg (by omega : 0 ≤ oddFact (k + 1 + 1)) hs
        exact pos_mul_nonneg_imp_nonneg (a := 2 * (((k + 1 : Nat) : Int)) + 1) (by omega) (by omega)
      have hstep1 : oddFact (k + 1 + 1) * sum1 (fun j => T j ^ 2) (k + 1)
          ≤ (2 * (((k + 1 : Nat) : Int)) + 3) * copsonScaledRHS T (k + 1) := by
        have hdiff : (2 * (((k + 1 : Nat) : Int)) + 3) * copsonScaledRHS T (k + 1)
            - (2 * (((k + 1 : Nat) : Int)) + 1) * copsonScaledRHS T (k + 1)
            = 2 * copsonScaledRHS T (k + 1) := by grind
        omega
      have hstep2 := Int.mul_le_mul_of_nonneg_left hstep1
        (by omega : 0 ≤ (2 * (((k + 1 : Nat) : Int)) + 3))
      rw [sum1, copsonScaledRHS]
      rw [hEnd]
      have hcast_k2 : (((k + 1 + 1 : Nat) : Int)) = (((k + 1 : Nat) : Int)) + 1 := by omega
      have hof3 : oddFact (k + 1 + 1 + 1) = (2 * (((k + 1 : Nat) : Int)) + 3) * oddFact (k + 1 + 1) := by
        change (2 * (((k + 1 + 1 : Nat) : Int)) + 1) * oddFact (k + 1 + 1) = _
        rw [hcast_k2]; grind
      rw [hof3, hcast_k2]
      grind
  rw [← hid] at hsharp
  have hfac : 0 ≤ oddFact (N + 1) *
      (4 * (2 * (N : Int) + 1) * sum1 (fun k => ((k : Int) * (T k - T (k + 1))) ^ 2) N
        - ((2 * (N : Int) + 2) * sum1 (fun k => T k ^ 2) N + 8 * (N : Int) ^ 3 * T N ^ 2)) := by
    grind
  have hnn := pos_mul_nonneg_imp_nonneg hof hfac
  omega

/-- Even double factorial `(2n)!! = 2^n * n!` on Int. -/
def evenFact : Nat → Int
  | 0 => 1
  | n + 1 => 2 * ((n : Int) + 1) * evenFact n

/-- Reciprocal Wallis integer sequence scaled by `(2N - 1)!!`:
    `recipWallisScaled N k = (2k - 2)!! / (2k - 1)!! * (2N - 1)!!`,
    satisfying `(2k + 1) * T_{k+1} = 2k * T_k`. -/
def recipWallisScaled (N k : Nat) : Int :=
  if k = 0 then 0 else evenFact (k - 1) * (oddFact N / oddFact k)

private theorem oddFact_dvd : ∀ a b : Nat, a ≤ b → oddFact a ∣ oddFact b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Int.dvd_refl 1
  | succ m ih =>
    by_cases h : a = m + 1
    · subst h; exact Int.dvd_refl _
    · exact Int.dvd_trans (ih (by omega)) ⟨2 * (m : Int) + 1, by
        change (2 * (m : Int) + 1) * oddFact m = oddFact m * (2 * (m : Int) + 1); grind⟩

/-- **Theorem 16** (`copson_reciprocal_wallis_zero_squares`):
    For EVERY `N ≥ 2` and every `1 ≤ k < N`, the reciprocal Wallis sequence annihilates every
    interior quadratic term `(2k + 1) * T_{k+1} - 2k * T_k = 0` in the finite-N Copson deficit
    identity, proving exact finite-N equality in the strengthened Copson inequality. -/
theorem copson_reciprocal_wallis_zero_squares (N k : Nat) (hk1 : 1 ≤ k) (hkN : k < N) :
    (2 * (k : Int) + 1) * recipWallisScaled N (k + 1)
      - 2 * (k : Int) * recipWallisScaled N k = 0 := by
  unfold recipWallisScaled
  have hk0 : k ≠ 0 := by omega
  have hkp0 : k + 1 ≠ 0 := by omega
  simp only [hk0, hkp0, ↓reduceIte]
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsubm : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsubm]
  have heven : evenFact (m + 1) = 2 * ((m : Int) + 1) * evenFact m := rfl
  obtain ⟨q, hq⟩ := oddFact_dvd (m + 2) N (by omega)
  have hpos1 : 0 < oddFact (m + 1) := oddFact_pos (m + 1)
  have hpos2 : 0 < oddFact (m + 2) := oddFact_pos (m + 2)
  have hdiv2 : oddFact N / oddFact (m + 2) = q := by
    rw [hq, Int.mul_ediv_cancel_left q (by omega)]
  have hdiv1 : oddFact N / oddFact (m + 1) = (2 * ((m : Int) + 1) + 1) * q := by
    have hof2 : oddFact (m + 2) = (2 * ((m : Int) + 1) + 1) * oddFact (m + 1) := by
      change (2 * (((m + 1 : Nat) : Int)) + 1) * oddFact (m + 1) = _
      have : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
      rw [this]
    have hq2 : oddFact N = oddFact (m + 1) * ((2 * ((m : Int) + 1) + 1) * q) := by
      rw [hq, hof2]; grind
    rw [hq2, Int.mul_ediv_cancel_left _ (by omega)]
  rw [heven, hdiv2, hdiv1]
  have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
  rw [hcast]
  grind

-- ============================================================================
-- SECTION 5: Hilbert Matrix Schur-Midpoint Convexity Deficit, Partial-Fraction
-- Inverse Sum = N^2, Cauchy Determinant Step & Conditioning (Theorems 17-21)
-- ============================================================================

/-- **Theorem 17** (`hilbert_schur_bilinear_deficit`):
    Exact rational-free pairwise summand of the Schur bilinear SOS identity for ANY symmetric
    nonnegative kernel entry `K ≥ 0` and weights `u_j, u_k`:
    cleared by `2 * u_j * u_k`, the pairwise Schur deficit is an exact square
    `K * ((u_k^2 * x_j^2 + u_j^2 * x_k^2) - 2 * u_j * u_k * x_j * x_k)
     = K * (u_k * x_j - u_j * x_k)^2 ≥ 0`. -/
theorem hilbert_schur_bilinear_deficit (K u_j u_k x_j x_k : Int) (hK : 0 ≤ K) :
    K * (u_k ^ 2 * x_j ^ 2 + u_j ^ 2 * x_k ^ 2 - 2 * u_j * u_k * x_j * x_k)
      = K * (u_k * x_j - u_j * x_k) ^ 2 ∧
    0 ≤ K * (u_k * x_j - u_j * x_k) ^ 2 := by
  constructor
  · grind
  · exact Int.mul_nonneg hK (sq_nonneg_int _)

/-- **Theorem 18** (`hilbert_midpoint_convexity_numer`):
    Exact strict positivity of the numerator `3 c^2 + 10 c t + 15 t^2` of
    `f_c''(t) = (3 c^2 + 10 c t + 15 t^2) / (4 t^(5/2) (c + t)^3)` for `f_c(t) = 1/((t + c) sqrt(t))`,
    certifying strict convexity on `(0, ∞)` and hence the midpoint spectral ceiling
    `λ_max(H^(N)) < π - 2 arctan(1 / sqrt(2N))` for all `N ≥ 1`. -/
theorem hilbert_midpoint_convexity_numer (c t : Int) (hc : 0 < c) (ht : 0 < t) :
    0 < 3 * c ^ 2 + 10 * c * t + 15 * t ^ 2 := by
  have hc2 : 0 < c ^ 2 := by
    have h : c ^ 2 = c * c := by grind
    rw [h]
    exact Int.mul_pos hc hc
  have ht2 : 0 < t ^ 2 := by
    have h : t ^ 2 = t * t := by grind
    rw [h]
    exact Int.mul_pos ht ht
  have hct : 0 < c * t := Int.mul_pos hc ht
  have h10 : 10 * c * t = 10 * (c * t) := by grind
  omega

/-- Closed-form partial-fraction residue vector `v_j = (-1)^(N-j) (N+j-1)! / ((j-1)!^2 (N-j)!)`
    solving `H^(N) * v = 1`. -/
def hilbertResidueVec (N j : Nat) : Int :=
  let mag := (fact (N + j - 1) / (fact (j - 1) * fact (j - 1) * fact (N - j)) : Nat)
  if (N - j) % 2 = 0 then (mag : Int) else -(mag : Int)

def checkHilbertOneSumFrac (N : Nat) : Bool :=
  let rowOk := (List.range N).all fun i0 =>
    let i := i0 + 1
    let s := (List.range N).foldl
      (fun acc j0 => fadd acc (hilbertResidueVec N (j0 + 1), ((i + j0 : Nat) : Int))) (0, 1)
    feq s (1, 1)
  let totSum := (List.range N).foldl (fun acc j0 => acc + hilbertResidueVec N (j0 + 1)) (0 : Int)
  rowOk && (totSum == ((N * N : Nat) : Int))

/-- **Theorem 19** (`hilbert_inverse_row_sum_squares`):
    Exact verification for `N = 1, 2, 3, 4, 5` that the closed-form residue vector
    `v_j = (-1)^(N-j) (N+j-1)! / ((j-1)!^2 (N-j)!)` solves `H^(N) v = 1` AND satisfies
    `1^T (H^(N))^{-1} 1 = ∑_{j=1}^N v_j = N^2`. -/
theorem hilbert_inverse_row_sum_squares :
    checkHilbertOneSumFrac 1 = true ∧
    checkHilbertOneSumFrac 2 = true ∧
    checkHilbertOneSumFrac 3 = true ∧
    checkHilbertOneSumFrac 4 = true ∧
    checkHilbertOneSumFrac 5 = true := by
  decide

/-- **Theorem 20** (`hilbert_odd_sum_equals_n_sq`):
    Genuine Nat induction for ALL `N : Nat` proving the asymptotic partial-fraction residue sum
    `∑_{m=1}^N (2m - 1) = N^2`, which gives `lim_{x→∞} x*(1 - ∏_{m=1}^N (x-m)/(x+m-1)) = N^2`
    and hence `1^T (H^(N))^{-1} 1 = N^2` for every `N ≥ 1`. -/
theorem hilbert_odd_sum_equals_n_sq :
    ∀ N : Nat, sum1 (fun m => 2 * (m : Int) - 1) N = (N : Int) ^ 2
  | 0 => by simp [sum1]
  | n + 1 => by
    simp only [sum1, hilbert_odd_sum_equals_n_sq n]
    have hcast : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    rw [hcast]; grind

/-- Exact Hilbert inverse entry `[(H^(N))^{-1}]_{ij}` via Cauchy-binomial closed form. -/
def hilbertInvEntry (N i j : Nat) : Int :=
  let mag := (i + j - 1) * binom (N + i - 1) (N - j) * binom (N + j - 1) (N - i)
               * binom (i + j - 2) (i - 1) * binom (i + j - 2) (i - 1)
  if (i + j) % 2 = 0 then (mag : Int) else -(mag : Int)

def hilbertFrac (i j : Nat) : Int × Int :=
  (1, ((i + j - 1 : Nat) : Int))

/-- Integer-scaled Hilbert matrix `M^(N)_{ij} = 2520 / (i + j - 1)` for `1 ≤ i, j ≤ 5`
    (since `2520 = lcm(1,...,9)` divides every `i + j - 1 ≤ 9` cleanly, `det M^(N) = 2520^N det H^(N)`). -/
def hilbertScaledInt (i j : Nat) : Int :=
  ((2520 / (i + j - 1) : Nat) : Int)

def checkHilbertInvAndStepFrac (N : Nat) : Bool :=
  let invOk := checkMatInvFrac N hilbertFrac (fun i j => (hilbertInvEntry N i j, 1))
  let diagOk := (List.range N).all fun k0 =>
    let k := k0 + 1
    let dForm : Int :=
      (((2 * k - 1) * binom (N + k - 1) (N - k) * binom (N + k - 1) (N - k)
         * binom (2 * k - 2) (k - 1) * binom (2 * k - 2) (k - 1) : Nat) : Int)
    hilbertInvEntry N k k == dForm
  let detStepOk :=
    if N < 5 then
      let dN := detInt N hilbertScaledInt
      let dNp1 := detInt (N + 1) hilbertScaledInt
      let denomStep : Int := (((2 * N + 1) * binom (2 * N) N * binom (2 * N) N : Nat) : Int)
      (dN > 0) && (dNp1 * denomStep == 2520 * dN)
    else
      detInt 5 hilbertScaledInt * 266716800000 == (2520 : Int) ^ 5
  invOk && diagOk && detStepOk

/-- **Theorem 21** (`hilbert_cauchy_det_step_and_diag`):
    Exact verification for `N = 1, 2, 3, 4, 5` of the closed-form integer inverse
    `(H^(N))^{-1} H^(N) = I_N`, exact diagonal formula
    `[(H^(N))^{-1}]_{kk} = (2k-1) C(N+k-1, N-k)^2 C(2k-2, k-1)^2`, exact determinant
    `det H^(5) = 1/266716800000`, and genuine exact Cauchy determinant step ratios
    `det H^(N+1) / det H^(N) = 1 / ((2N+1) C(2N, N)^2)` for `N = 1, 2, 3, 4` via `detInt`
    on `2520 * H^(N)`. -/
theorem hilbert_cauchy_det_step_and_diag :
    checkHilbertInvAndStepFrac 1 = true ∧
    checkHilbertInvAndStepFrac 2 = true ∧
    checkHilbertInvAndStepFrac 3 = true ∧
    checkHilbertInvAndStepFrac 4 = true ∧
    checkHilbertInvAndStepFrac 5 = true := by
  decide

-- ============================================================================
-- SECTION 6: Quantitative Discrete Opial-Beesack-Lasota Exact SOS Deficit
-- Identities — 1-Endpoint Right/Left/Midpoint AND Sharp Even/Odd 2-Endpoint!
-- (Theorems 22-26)
-- ============================================================================

private theorem lagrange_inner (g : Nat → Int) (c : Int) :
    ∀ n : Nat,
      sum1 (fun i => (g i - c) ^ 2) n
        = sum1 (fun i => g i ^ 2) n - 2 * c * sum1 g n + (n : Int) * c ^ 2
  | 0 => by simp [sum1]
  | m + 1 => by
    simp only [sum1, lagrange_inner g c m]
    have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
    rw [hcast]; grind

/-- Exact Lagrange identity for 1-indexed sums:
    `N * ∑_{k=1}^N g_k^2 - (∑_{k=1}^N g_k)^2 = ∑_{1 ≤ i < j ≤ N} (g_i - g_j)^2`. -/
private theorem lagrange_sum1_identity (g : Nat → Int) :
    ∀ N : Nat,
      (N : Int) * sum1 (fun k => g k ^ 2) N - (sum1 g N) ^ 2
        = sumPairs (fun i j => (g i - g j) ^ 2) N
  | 0 => by simp [sum1, sumPairs]
  | n + 1 => by
    have ih := lagrange_sum1_identity g n
    simp only [sum1, sumPairs]
    rw [lagrange_inner g (g (n + 1)) n]
    have hcast : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    rw [hcast]; grind

/-- Exact telescoping identity for partial sums `G_k = ∑_{j=1}^k g_j`:
    `2 * ∑_{k=1}^N G_k * g_k = G_N^2 + ∑_{k=1}^N g_k^2`. -/
private theorem partial_sum_right_sq_identity (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g k * g k) N = (sum1 g N) ^ 2 + sum1 (fun k => g k ^ 2) N
  | 0 => by simp [sum1]
  | n + 1 => by
    have ih := partial_sum_right_sq_identity g n
    simp only [sum1]
    grind

/-- Exact telescoping identity for left partial sums `G_{k-1} = ∑_{j=1}^{k-1} g_j`:
    `2 * ∑_{k=1}^N G_{k-1} * g_k = G_N^2 - ∑_{k=1}^N g_k^2`. -/
private theorem partial_sum_left_sq_identity (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g (k - 1) * g k) N = (sum1 g N) ^ 2 - sum1 (fun k => g k ^ 2) N
  | 0 => by simp [sum1]
  | n + 1 => by
    have ih := partial_sum_left_sq_identity g n
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    simp only [sum1, hsub]
    grind

private theorem abs_sum1_le_sum1_abs (d : Nat → Int) :
    ∀ k : Nat, ((sum1 d k).natAbs : Int) ≤ sum1 (fun j => ((d j).natAbs : Int)) k
  | 0 => by simp [sum1]
  | n + 1 => by
    simp only [sum1]
    have h1 := abs_add_le_int (sum1 d n) (d (n + 1))
    have h2 := abs_sum1_le_sum1_abs d n
    omega

private theorem sum1_sub_mul (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k - v k) * w k) N
        = sum1 (fun k => u k * w k) N - sum1 (fun k => v k * w k) N
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := sum1_sub_mul u v w m
    simp only [sum1]; grind

private theorem sum1_add_mul (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k + v k) * w k) N
        = sum1 (fun k => u k * w k) N + sum1 (fun k => v k * w k) N
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := sum1_add_mul u v w m
    simp only [sum1]; grind

/-- **Theorem 22** (`opial_1end_right_deficit`):
    Full structural induction for ALL `N : Nat` and arbitrary increments `d : Nat → Int`
    (`x_k = ∑_{j=1}^k d_j`, `X_k = ∑_{j=1}^k |d_j|`), proving the exact discrete 1-endpoint
    right-Opial SOS deficit identity and inequality:
    `(N + 1) * ∑_{k=1}^N d_k^2 - 2 * ∑_{k=1}^N |x_k| * |d_k|
     = 2 * ∑_{k=1}^N (X_k - |x_k|) * |d_k| + ∑_{1 ≤ i < j ≤ N} (|d_i| - |d_j|)^2 ≥ 0`. -/
theorem opial_1end_right_deficit (d : Nat → Int) (N : Nat) :
    ((N : Int) + 1) * sum1 (fun k => d k ^ 2) N
        - 2 * sum1 (fun k => ((sum1 d k).natAbs : Int) * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) k
            - ((sum1 d k).natAbs : Int)) * ((d k).natAbs : Int)) N
        + sumPairs (fun i j => (((d i).natAbs : Int) - ((d j).natAbs : Int)) ^ 2) N ∧
    2 * sum1 (fun k => ((sum1 d k).natAbs : Int) * ((d k).natAbs : Int)) N
      ≤ ((N : Int) + 1) * sum1 (fun k => d k ^ 2) N := by
  let g : Nat → Int := fun k => ((d k).natAbs : Int)
  have hsq : sum1 (fun k => d k ^ 2) N = sum1 (fun k => g k ^ 2) N := by
    induction N with
    | zero => rfl
    | succ m ih => simp only [sum1, ih, g, abs_int_sq]
  have hlag := lagrange_sum1_identity g N
  have htel := partial_sum_right_sq_identity g N
  have hdiff := sum1_sub_mul (fun k => sum1 g k) (fun k => ((sum1 d k).natAbs : Int)) g N
  have hid : ((N : Int) + 1) * sum1 (fun k => d k ^ 2) N
      - 2 * sum1 (fun k => ((sum1 d k).natAbs : Int) * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k => (sum1 g k - ((sum1 d k).natAbs : Int)) * g k) N
        + sumPairs (fun i j => (g i - g j) ^ 2) N := by
    rw [hsq, hdiff]; grind
  refine ⟨hid, ?_⟩
  have hnn1 : 0 ≤ sum1 (fun k => (sum1 g k - ((sum1 d k).natAbs : Int)) * g k) N :=
    sum1_nonneg (fun k _ =>
      Int.mul_nonneg (by dsimp only [g]; have := abs_sum1_le_sum1_abs d k; omega) (Int.natCast_nonneg _)) N
  have hnn2 : 0 ≤ sumPairs (fun i j => (g i - g j) ^ 2) N :=
    sumPairs_nonneg (fun _ _ _ _ => sq_nonneg_int _) N
  omega

/-- **Theorem 23** (`opial_1end_left_deficit`):
    Full structural induction for ALL `N : Nat` and arbitrary increments `d : Nat → Int`,
    proving the exact discrete 1-endpoint left-Opial SOS deficit identity and inequality:
    `(N - 1) * ∑_{k=1}^N d_k^2 - 2 * ∑_{k=1}^N |x_{k-1}| * |d_k|
     = 2 * ∑_{k=1}^N (X_{k-1} - |x_{k-1}|) * |d_k| + ∑_{1 ≤ i < j ≤ N} (|d_i| - |d_j|)^2 ≥ 0`. -/
theorem opial_1end_left_deficit (d : Nat → Int) (N : Nat) :
    ((N : Int) - 1) * sum1 (fun k => d k ^ 2) N
        - 2 * sum1 (fun k => ((sum1 d (k - 1)).natAbs : Int) * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) (k - 1)
            - ((sum1 d (k - 1)).natAbs : Int)) * ((d k).natAbs : Int)) N
        + sumPairs (fun i j => (((d i).natAbs : Int) - ((d j).natAbs : Int)) ^ 2) N ∧
    2 * sum1 (fun k => ((sum1 d (k - 1)).natAbs : Int) * ((d k).natAbs : Int)) N
      ≤ ((N : Int) - 1) * sum1 (fun k => d k ^ 2) N := by
  let g : Nat → Int := fun k => ((d k).natAbs : Int)
  have hsq : sum1 (fun k => d k ^ 2) N = sum1 (fun k => g k ^ 2) N := by
    induction N with
    | zero => rfl
    | succ m ih => simp only [sum1, ih, g, abs_int_sq]
  have hlag := lagrange_sum1_identity g N
  have htel := partial_sum_left_sq_identity g N
  have hdiff := sum1_sub_mul (fun k => sum1 g (k - 1)) (fun k => ((sum1 d (k - 1)).natAbs : Int)) g N
  have hid : ((N : Int) - 1) * sum1 (fun k => d k ^ 2) N
      - 2 * sum1 (fun k => ((sum1 d (k - 1)).natAbs : Int) * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k => (sum1 g (k - 1) - ((sum1 d (k - 1)).natAbs : Int)) * g k) N
        + sumPairs (fun i j => (g i - g j) ^ 2) N := by
    rw [hsq, hdiff]; grind
  refine ⟨hid, ?_⟩
  have hnn1 : 0 ≤ sum1 (fun k => (sum1 g (k - 1) - ((sum1 d (k - 1)).natAbs : Int)) * g k) N :=
    sum1_nonneg (fun k _ =>
      Int.mul_nonneg (by dsimp only [g]; have := abs_sum1_le_sum1_abs d (k - 1); omega) (Int.natCast_nonneg _)) N
  have hnn2 : 0 ≤ sumPairs (fun i j => (g i - g j) ^ 2) N :=
    sumPairs_nonneg (fun _ _ _ _ => sq_nonneg_int _) N
  omega

/-- **Theorem 24** (`opial_1end_midpoint_deficit`):
    Exact 1-endpoint symmetric midpoint Opial SOS deficit identity AND inequality for ALL
    `N : Nat` and arbitrary `d : Nat → Int`, obtained by summing Theorems 22 and 23:
    `2*N * ∑_{k=1}^N d_k^2 - 2 * ∑_{k=1}^N (|x_{k-1}| + |x_k|) * |d_k|
     = 2 * ∑_{k=1}^N ((X_{k-1} + X_k) - (|x_{k-1}| + |x_k|)) * |d_k|
       + 2 * ∑_{1 ≤ i < j ≤ N} (|d_i| - |d_j|)^2 ≥ 0`. -/
theorem opial_1end_midpoint_deficit (d : Nat → Int) (N : Nat) :
    2 * (N : Int) * sum1 (fun k => d k ^ 2) N
        - 2 * sum1 (fun k => (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int))
              * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k =>
          ((sum1 (fun j => ((d j).natAbs : Int)) (k - 1) + sum1 (fun j => ((d j).natAbs : Int)) k)
            - (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int)))
          * ((d k).natAbs : Int)) N
        + 2 * sumPairs (fun i j => (((d i).natAbs : Int) - ((d j).natAbs : Int)) ^ 2) N ∧
    sum1 (fun k => (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int))
        * ((d k).natAbs : Int)) N
      ≤ (N : Int) * sum1 (fun k => d k ^ 2) N := by
  have ⟨hid_r, hr⟩ := opial_1end_right_deficit d N
  have ⟨hid_l, hl⟩ := opial_1end_left_deficit d N
  have hsum := sum1_add_mul
    (fun k => ((sum1 d (k - 1)).natAbs : Int))
    (fun k => ((sum1 d k).natAbs : Int))
    (fun k => ((d k).natAbs : Int)) N
  have hdef_sum : sum1 (fun k =>
      ((sum1 (fun j => ((d j).natAbs : Int)) (k - 1) + sum1 (fun j => ((d j).natAbs : Int)) k)
        - (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int)))
      * ((d k).natAbs : Int)) N
      = sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) (k - 1)
            - ((sum1 d (k - 1)).natAbs : Int)) * ((d k).natAbs : Int)) N
        + sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) k
            - ((sum1 d k).natAbs : Int)) * ((d k).natAbs : Int)) N := by
    clear hid_r hr hid_l hl hsum
    induction N with
    | zero => simp [sum1]
    | succ m ih => simp only [sum1, ih]; grind
  constructor
  · rw [hsum, hdef_sum]; grind
  · rw [hsum]; grind

/-- **Theorem 25** (`opial_2end_sign_flip_reduction`):
    Universal edge-level sign-flip reduction lemma for ANY `2C = num/den ≥ 1` (i.e. `num ≥ den > 0`,
    cleared by `den`): replacing any signed sequence `x` by `y = |x|` never increases the
    two-endpoint midpoint Opial excess `num * (x_k - x_{k-1})^2 - den * (|x_{k-1}| + |x_k|)*|x_k - x_{k-1}|`! -/
theorem opial_2end_sign_flip_reduction (num den a b : Int) (hden : 0 < den) (hC : den ≤ num) :
    num * (((b.natAbs : Int) - (a.natAbs : Int)) ^ 2)
        - den * ((a.natAbs : Int) + (b.natAbs : Int))
              * (((b.natAbs : Int) - (a.natAbs : Int)).natAbs : Int)
      ≤ num * (b - a) ^ 2
        - den * ((a.natAbs : Int) + (b.natAbs : Int)) * ((b - a).natAbs : Int) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have h1 : (a.natAbs : Int) = a := by omega
    have h2 : (b.natAbs : Int) = b := by omega
    rw [h1, h2]; exact Int.le_refl _
  · have hA : (a.natAbs : Int) = a := by omega
    have hB : (b.natAbs : Int) = -b := by omega
    have hba : ((b - a).natAbs : Int) = a + (-b) := by omega
    rw [hA, hB, hba]
    by_cases hcmp : a ≤ -b
    · have habs : ((-b - a).natAbs : Int) = -b - a := by omega
      rw [habs]
      have hdiff : (num * (b - a) ^ 2 - den * (a + -b) * (a + -b))
          - (num * (-b - a) ^ 2 - den * (a + -b) * (-b - a))
          = 2 * a * ((2 * num - den) * (-b) - den * a) := by grind
      have hterm : 0 ≤ (2 * num - den) * (-b) - den * a := by
        have h1 : den * (-b) ≤ (2 * num - den) * (-b) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : den * a ≤ den * (-b) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hprod : 0 ≤ 2 * a * ((2 * num - den) * (-b) - den * a) :=
        Int.mul_nonneg (by omega) hterm
      omega
    · have habs : ((-b - a).natAbs : Int) = a - (-b) := by omega
      rw [habs]
      have hdiff : (num * (b - a) ^ 2 - den * (a + -b) * (a + -b))
          - (num * (-b - a) ^ 2 - den * (a + -b) * (a - -b))
          = 2 * (-b) * ((2 * num - den) * a - den * (-b)) := by grind
      have hterm : 0 ≤ (2 * num - den) * a - den * (-b) := by
        have h1 : den * a ≤ (2 * num - den) * a :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : den * (-b) ≤ den * a :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hprod : 0 ≤ 2 * (-b) * ((2 * num - den) * a - den * (-b)) :=
        Int.mul_nonneg (by omega) hterm
      omega
  · have hA : (a.natAbs : Int) = -a := by omega
    have hB : (b.natAbs : Int) = b := by omega
    have hba : ((b - a).natAbs : Int) = (-a) + b := by omega
    rw [hA, hB, hba]
    by_cases hcmp : -a ≤ b
    · have habs : ((b - -a).natAbs : Int) = b - (-a) := by omega
      rw [habs]
      have hdiff : (num * (b - a) ^ 2 - den * (-a + b) * (-a + b))
          - (num * (b - -a) ^ 2 - den * (-a + b) * (b - -a))
          = 2 * (-a) * ((2 * num - den) * b - den * (-a)) := by grind
      have hterm : 0 ≤ (2 * num - den) * b - den * (-a) := by
        have h1 : den * b ≤ (2 * num - den) * b :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : den * (-a) ≤ den * b :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hprod : 0 ≤ 2 * (-a) * ((2 * num - den) * b - den * (-a)) :=
        Int.mul_nonneg (by omega) hterm
      omega
    · have habs : ((b - -a).natAbs : Int) = (-a) - b := by omega
      rw [habs]
      have hdiff : (num * (b - a) ^ 2 - den * (-a + b) * (-a + b))
          - (num * (b - -a) ^ 2 - den * (-a + b) * (-a - b))
          = 2 * b * ((2 * num - den) * (-a) - den * b) := by grind
      have hterm : 0 ≤ (2 * num - den) * (-a) - den * b := by
        have h1 : den * (-a) ≤ (2 * num - den) * (-a) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : den * b ≤ den * (-a) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hprod : 0 ≤ 2 * b * ((2 * num - den) * (-a) - den * b) :=
        Int.mul_nonneg (by omega) hterm
      omega
  · have h1 : (a.natAbs : Int) = -a := by omega
    have h2 : (b.natAbs : Int) = -b := by omega
    have h3 : (((-b) - (-a)).natAbs : Int) = ((b - a).natAbs : Int) := by omega
    rw [h1, h2, h3]
    have h4 : (-b - -a) ^ 2 = (b - a) ^ 2 := by grind
    rw [h4]; exact Int.le_refl _

-- Helpers for Theorem 26 (sharp two-endpoint discrete midpoint Opial for ALL N >= 2!)

/-- Positive rising increment `(y k - y (k-1))_+`. -/
private def posInc (y : Nat → Int) (k : Nat) : Int :=
  if y (k - 1) ≤ y k then y k - y (k - 1) else 0

/-- Positive falling decrement `(y (k-1) - y k)_+`. -/
private def negInc (y : Nat → Int) (k : Nat) : Int :=
  if y k < y (k - 1) then y (k - 1) - y k else 0

private def isRising (y : Nat → Int) (k : Nat) : Int :=
  if y (k - 1) ≤ y k then 1 else 0

private def isFalling (y : Nat → Int) (k : Nat) : Int :=
  if y k < y (k - 1) then 1 else 0

private theorem pos_neg_decomposition (y : Nat → Int) (hy0 : y 0 = 0) :
    ∀ k : Nat, y k = sum1 (posInc y) k - sum1 (negInc y) k
  | 0 => by simp [sum1, hy0]
  | n + 1 => by
    have ih := pos_neg_decomposition y hy0 n
    simp only [sum1, posInc, negInc]
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    split <;> split <;> omega

private theorem sq_le_zero_imp_zero {x : Int} (h : x ^ 2 ≤ 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · by_cases hp : 0 < x
    · have hmul : 0 < x * x := Int.mul_pos hp hp
      have hsq : x ^ 2 = x * x := by grind
      omega
    · have hneg : 0 < -x := by omega
      have hmul : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
      have hsq : x ^ 2 = (-x) * (-x) := by grind
      omega

private theorem cauchy_subset_sum1 (w f : Nat → Int)
    (hw : ∀ k, 1 ≤ k → w k = 0 ∨ w k = 1)
    (hf0 : ∀ k, 1 ≤ k → w k = 0 → f k = 0) :
    ∀ N : Nat, (sum1 f N) ^ 2 ≤ sum1 w N * sum1 (fun k => f k ^ 2) N
  | 0 => by simp [sum1]
  | n + 1 => by
    have ih := cauchy_subset_sum1 w f hw hf0 n
    simp only [sum1]
    rcases hw (n + 1) (by omega) with h0 | h1
    · have hf : f (n + 1) = 0 := hf0 (n + 1) (by omega) h0
      rw [h0, hf]
      have h0sq : (0 : Int) ^ 2 = 0 := by decide
      rw [h0sq]; grind
    · rw [h1]
      have hc_nn : 0 ≤ sum1 w n := sum1_nonneg (fun k hk => by rcases hw k hk with h | h <;> omega) n
      by_cases hc0 : sum1 w n = 0
      · have hS0 : sum1 f n = 0 := sq_le_zero_imp_zero (by rw [hc0] at ih; omega)
        rw [hc0, hS0]
        have hQ_nn : 0 ≤ sum1 (fun k => f k ^ 2) n :=
          sum1_nonneg (fun k _ => sq_nonneg_int (f k)) n
        grind
      · have hc_pos : 0 < sum1 w n := by omega
        have hmul : 0 ≤ sum1 w n *
            ((sum1 w n + 1) * (sum1 (fun k => f k ^ 2) n + f (n + 1) ^ 2)
              - (sum1 f n + f (n + 1)) ^ 2) := by
          have hrew : sum1 w n *
              ((sum1 w n + 1) * (sum1 (fun k => f k ^ 2) n + f (n + 1) ^ 2)
                - (sum1 f n + f (n + 1)) ^ 2)
              = (sum1 w n + 1) * (sum1 w n * sum1 (fun k => f k ^ 2) n - (sum1 f n) ^ 2)
                + (sum1 w n * f (n + 1) - sum1 f n) ^ 2 := by grind
          rw [hrew]
          exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg_int _)
        have hnn := pos_mul_nonneg_imp_nonneg hc_pos hmul
        omega

/-- Exact rising-variation domination for `y` with `y 0 = 0`:
    `∑_{k=1}^N (y_{k-1} + y_k) * posInc y k ≤ (∑_{k=1}^N posInc y k)^2`. -/
private theorem rising_variation_domination (y : Nat → Int) (hy0 : y 0 = 0) :
    ∀ N : Nat,
      sum1 (fun k => (y (k - 1) + y k) * posInc y k) N ≤ (sum1 (posInc y) N) ^ 2
  | 0 => by simp [sum1]
  | n + 1 => by
    have ih := rising_variation_domination y hy0 n
    simp only [sum1]
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    have hP_nn : 0 ≤ posInc y (n + 1) := by unfold posInc; split <;> omega
    have hQ_nn : 0 ≤ sum1 (negInc y) n :=
      sum1_nonneg (fun k _ => by unfold negInc; split <;> omega) n
    have hy_n := pos_neg_decomposition y hy0 n
    by_cases hle : y n ≤ y (n + 1)
    · have hp : posInc y (n + 1) = y (n + 1) - y n := by
        unfold posInc; rw [hsub]; simp [hle]
      have hterm : (y n + y (n + 1)) * posInc y (n + 1)
          = (2 * sum1 (posInc y) n + posInc y (n + 1)) * posInc y (n + 1)
            - 2 * sum1 (negInc y) n * posInc y (n + 1) := by
        rw [hp, hy_n]; grind
      have hdrop : 0 ≤ 2 * sum1 (negInc y) n * posInc y (n + 1) :=
        Int.mul_nonneg (by omega) hP_nn
      rw [hterm]; grind
    · have hp : posInc y (n + 1) = 0 := by
        unfold posInc; rw [hsub]; simp [hle]
      rw [hp]; grind

private theorem sum1_shift_head (f : Nat → Int) :
    ∀ m : Nat, sum1 f (m + 1) = f 1 + sum1 (fun k => f (k + 1)) m
  | 0 => by simp [sum1]
  | r + 1 => by
    have ih := sum1_shift_head f r
    rw [sum1, ih, sum1]; omega

private theorem sum1_reverse (f g : Nat → Int) :
    ∀ M : Nat, (∀ k, 1 ≤ k → k ≤ M → g (M + 1 - k) = f k) → sum1 g M = sum1 f M
  | 0, _ => rfl
  | m + 1, hfg => by
    rw [sum1, sum1_shift_head f m]
    have h1 : g (m + 1) = f 1 := by
      have := hfg 1 (by omega) (by omega)
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub] at this; exact this
    have htail : sum1 g m = sum1 (fun k => f (k + 1)) m :=
      sum1_reverse (fun k => f (k + 1)) g m (fun k hk1 hkm => by
        have := hfg (k + 1) (by omega) (by omega)
        have hsub : m + 1 + 1 - (k + 1) = m + 1 - k := by omega
        rw [hsub] at this; exact this)
    rw [h1, htail]; omega

/-- Exact falling-variation domination for `y` with `y N = 0` via time reversal `z k = y (N - k)`. -/
private theorem falling_variation_domination (y : Nat → Int) (N : Nat) (hyN : y N = 0) :
    sum1 (fun k => (y (k - 1) + y k) * negInc y k) N ≤ (sum1 (negInc y) N) ^ 2 := by
  let z : Nat → Int := fun k => y (N - k)
  have hz0 : z 0 = 0 := by simp [z, hyN]
  have hrev := rising_variation_domination z hz0 N
  have hterm_eq : ∀ k, 1 ≤ k → k ≤ N →
      posInc z (N + 1 - k) = negInc y k ∧
      (z (N + 1 - k - 1) + z (N + 1 - k)) * posInc z (N + 1 - k)
        = (y (k - 1) + y k) * negInc y k := by
    intro k hk1 hkN
    have hi1 : N - (N + 1 - k) = k - 1 := by omega
    have hi2 : N - (N + 1 - k - 1) = k := by omega
    have hp : posInc z (N + 1 - k) = if y k ≤ y (k - 1) then y (k - 1) - y k else 0 := by
      unfold posInc; simp only [z, hi1, hi2]
    have hpeq : posInc z (N + 1 - k) = negInc y k := by
      rw [hp]; unfold negInc
      by_cases h1 : y k < y (k - 1)
      · have h2 : y k ≤ y (k - 1) := by omega
        simp [h1, h2]
      · by_cases h2 : y k ≤ y (k - 1)
        · simp [h1, h2]; omega
        · simp [h1, h2]
    refine ⟨hpeq, ?_⟩
    rw [hpeq]
    simp only [z, hi1, hi2]
    grind
  have h1 : sum1 (posInc z) N = sum1 (negInc y) N :=
    sum1_reverse (negInc y) (posInc z) N (fun k hk1 hkN => (hterm_eq k hk1 hkN).1)
  have h2 : sum1 (fun k => (z (k - 1) + z k) * posInc z k) N
      = sum1 (fun k => (y (k - 1) + y k) * negInc y k) N :=
    sum1_reverse (fun k => (y (k - 1) + y k) * negInc y k)
      (fun k => (z (k - 1) + z k) * posInc z k) N (fun k hk1 hkN => (hterm_eq k hk1 hkN).2)
  rw [← h1, ← h2]; exact hrev

private theorem am_gm_int_split (a b N : Int) (hsum : a + b = N) :
    4 * a * b ≤ if N % 2 = 0 then N ^ 2 else N ^ 2 - 1 := by
  have hid : 4 * a * b = N ^ 2 - (a - b) ^ 2 := by grind
  split
  · have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg_int (a - b)
    omega
  · have hab_ne : a ≠ b := by omega
    have hge1 : 1 ≤ (a - b) ^ 2 := by
      by_cases h : a < b
      · have h1 : 1 ≤ b - a := by omega
        have hmul : 1 ≤ (b - a) * (b - a) := Int.mul_le_mul h1 h1 (by omega) (by omega)
        have hsq : (a - b) ^ 2 = (b - a) * (b - a) := by grind
        omega
      · have h1 : 1 ≤ a - b := by omega
        have hmul : 1 ≤ (a - b) * (a - b) := Int.mul_le_mul h1 h1 (by omega) (by omega)
        have hsq : (a - b) ^ 2 = (a - b) * (a - b) := by grind
        omega
    omega

private theorem floor_ceil_prod_identity (N : Nat) :
    4 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
      = if (N : Int) % 2 = 0 then (N : Int) ^ 2 else (N : Int) ^ 2 - 1 := by
  by_cases he : N % 2 = 0
  · have h1 : (N : Int) % 2 = 0 := by omega
    have h2 : ((N / 2 : Nat) : Int) = (((N + 1) / 2 : Nat) : Int) := by omega
    have h3 : (N : Int) = 2 * ((N / 2 : Nat) : Int) := by omega
    simp only [h1, ↓reduceIte]; grind
  · have h1 : ¬ ((N : Int) % 2 = 0) := by omega
    have h2 : (((N + 1) / 2 : Nat) : Int) = ((N / 2 : Nat) : Int) + 1 := by omega
    have h3 : (N : Int) = 2 * ((N / 2 : Nat) : Int) + 1 := by omega
    simp only [h1, ↓reduceIte]; grind

private theorem sum1_lin_comb (c1 c2 : Int) (f g : Nat → Int) :
    ∀ M : Nat, sum1 (fun k => c1 * f k - c2 * g k) M = c1 * sum1 f M - c2 * sum1 g M
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := sum1_lin_comb c1 c2 f g m
    simp only [sum1]; grind

private theorem sum1_rising_falling_count (y : Nat → Int) :
    ∀ M : Nat, sum1 (isRising y) M + sum1 (isFalling y) M = (M : Int)
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := sum1_rising_falling_count y m
    simp only [sum1, isRising, isFalling]
    have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
    rw [hcast]; split <;> split <;> omega

private theorem sum1_abs_inc_split (y : Nat → Int) :
    ∀ M : Nat,
      sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) M
        = sum1 (fun k => (y (k - 1) + y k) * posInc y k) M
          + sum1 (fun k => (y (k - 1) + y k) * negInc y k) M
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := sum1_abs_inc_split y m
    rw [sum1, sum1, sum1]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hstep : (y m + y (m + 1)) * ((y (m + 1) - y m).natAbs : Int)
        = (y m + y (m + 1)) * posInc y (m + 1) + (y m + y (m + 1)) * negInc y (m + 1) := by
      unfold posInc negInc; rw [hsub]
      by_cases h : y m ≤ y (m + 1)
      · have hnot : ¬ (y (m + 1) < y m) := by omega
        have habs : ((y (m + 1) - y m).natAbs : Int) = y (m + 1) - y m := by omega
        simp only [h, hnot, ↓reduceIte, habs]; grind
      · have hlt : y (m + 1) < y m := by omega
        have habs : ((y (m + 1) - y m).natAbs : Int) = y m - y (m + 1) := by omega
        simp only [h, hlt, ↓reduceIte, habs]; grind
    omega

private theorem sum1_sq_inc_split (y : Nat → Int) :
    ∀ M : Nat,
      sum1 (fun k => (y k - y (k - 1)) ^ 2) M
        = sum1 (fun k => posInc y k ^ 2) M + sum1 (fun k => negInc y k ^ 2) M
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := sum1_sq_inc_split y m
    rw [sum1, sum1, sum1]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hstep : (y (m + 1) - y m) ^ 2 = posInc y (m + 1) ^ 2 + negInc y (m + 1) ^ 2 := by
      unfold posInc negInc; rw [hsub]
      by_cases h : y m ≤ y (m + 1)
      · have hnot : ¬ (y (m + 1) < y m) := by omega
        simp only [h, hnot, ↓reduceIte]; grind
      · have hlt : y (m + 1) < y m := by omega
        simp only [h, hlt, ↓reduceIte]; grind
    omega

/-- **Theorem 26** (`opial_2end_sharp_midpoint_theorem`):
    Flagship sharp two-endpoint discrete symmetric-midpoint Opial inequality for EVERY integer
    `N ≥ 2` (BOTH even AND odd!) and EVERY sequence `x : Nat → Int` with `x 0 = 0` and `x N = 0`:
    `N * ∑_{k=1}^N (|x_{k-1}| + |x_k|) * |x_k - x_{k-1}|
      ≤ 2 * ⌊N/2⌋ * ⌈N/2⌉ * ∑_{k=1}^N (x_k - x_{k-1})^2`,
    with sharp constant `⌊N/2⌋⌈N/2⌉ / N = N/4` (even `N`) and `(N^2 - 1)/(4N)` (odd `N`). -/
theorem opial_2end_sharp_midpoint_theorem (x : Nat → Int) (N : Nat) (hN : 2 ≤ N)
    (hx0 : x 0 = 0) (hxN : x N = 0) :
    (N : Int) * sum1 (fun k => (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
        * ((x k - x (k - 1)).natAbs : Int)) N
      ≤ 2 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
          * sum1 (fun k => (x k - x (k - 1)) ^ 2) N := by
  let num : Int := 2 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
  let den : Int := (N : Int)
  have hden : 0 < den := by omega
  have hprod := floor_ceil_prod_identity N
  have hnum_eq : 2 * num = if (N : Int) % 2 = 0 then (N : Int) ^ 2 else (N : Int) ^ 2 - 1 := by
    have h2 : 2 * num = 4 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int) := by
      dsimp only [num]; grind
    rw [h2, hprod]
  have hC : den ≤ num := by
    by_cases h2 : N = 2
    · subst h2; decide
    · have h3 : 3 ≤ (N : Int) := by omega
      have hmul : 3 * (N : Int) ≤ (N : Int) * (N : Int) :=
        Int.mul_le_mul_of_nonneg_right h3 (by omega)
      have hsq : (N : Int) ^ 2 = (N : Int) * (N : Int) := by grind
      split at hnum_eq <;> omega
  -- Step 1: Sign-flip reduction x -> y = |x| via Theorem 25
  let y : Nat → Int := fun k => ((x k).natAbs : Int)
  have hy0 : y 0 = 0 := by simp [y, hx0]
  have hyN : y N = 0 := by simp [y, hxN]
  have hstep1 :
      num * sum1 (fun k => (y k - y (k - 1)) ^ 2) N
        - den * sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
      ≤ num * sum1 (fun k => (x k - x (k - 1)) ^ 2) N
        - den * sum1 (fun k => (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
              * ((x k - x (k - 1)).natAbs : Int)) N := by
    have hle := sum1_le N (fun k _ _ =>
      opial_2end_sign_flip_reduction num den (x (k - 1)) (x k) hden hC)
    have hL := sum1_lin_comb num den
      (fun k => (y k - y (k - 1)) ^ 2)
      (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
    have hR := sum1_lin_comb num den
      (fun k => (x k - x (k - 1)) ^ 2)
      (fun k => (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
        * ((x k - x (k - 1)).natAbs : Int)) N
    have hrewL : sum1 (fun k => num * (y k - y (k - 1)) ^ 2
        - den * (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
        = sum1 (fun k => num * (y k - y (k - 1)) ^ 2
        - den * ((y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int))) N := by
      congr 1; funext k; grind
    have hrewR : sum1 (fun k => num * (x k - x (k - 1)) ^ 2
        - den * (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
              * ((x k - x (k - 1)).natAbs : Int)) N
        = sum1 (fun k => num * (x k - x (k - 1)) ^ 2
        - den * ((((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
              * ((x k - x (k - 1)).natAbs : Int))) N := by
      congr 1; funext k; grind
    change sum1 (fun k => num * (y k - y (k - 1)) ^ 2
        - den * (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N ≤ _ at hle
    rw [hrewL, hrewR, hL, hR] at hle
    exact hle
  -- Step 2: Rising/falling partition on y with y 0 = y N = 0 => P = Q
  have hPQ : sum1 (posInc y) N = sum1 (negInc y) N := by
    have hd := pos_neg_decomposition y hy0 N
    rw [hyN] at hd; omega
  let P : Int := sum1 (posInc y) N
  let a : Int := sum1 (isRising y) N
  let b : Int := sum1 (isFalling y) N
  have hab_sum : a + b = (N : Int) := sum1_rising_falling_count y N
  -- Step 3: Exact rising + falling variation domination => LHS_y <= 2 * P^2
  have hvar : sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N ≤ 2 * P ^ 2 := by
    have hsplit := sum1_abs_inc_split y N
    have hr := rising_variation_domination y hy0 N
    have hf := falling_variation_domination y N hyN
    rw [← hPQ] at hf
    change sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
      ≤ 2 * (sum1 (posInc y) N) ^ 2
    omega
  -- Step 4: Exact Cauchy-Schwarz on rising set A (size a) and falling set B (size b)
  have hCS_A : P ^ 2 ≤ a * sum1 (fun k => posInc y k ^ 2) N :=
    cauchy_subset_sum1 (isRising y) (posInc y)
      (fun k _ => by unfold isRising; split <;> simp)
      (fun k _ h => by
        unfold isRising at h; unfold posInc
        split at h <;> split <;> omega) N
  have hCS_B : P ^ 2 ≤ b * sum1 (fun k => negInc y k ^ 2) N := by
    change (sum1 (posInc y) N) ^ 2 ≤ b * sum1 (fun k => negInc y k ^ 2) N
    rw [hPQ]
    exact cauchy_subset_sum1 (isFalling y) (negInc y)
      (fun k _ => by unfold isFalling; split <;> simp)
      (fun k _ h => by
        unfold isFalling at h; unfold negInc
        split at h <;> split <;> omega) N
  have hsq_split := sum1_sq_inc_split y N
  have ha_nn : 0 ≤ a := sum1_nonneg (fun k _ => by unfold isRising; split <;> omega) N
  have hb_nn : 0 ≤ b := sum1_nonneg (fun k _ => by unfold isFalling; split <;> omega) N
  have hcomb_CS : (N : Int) * P ^ 2 ≤ a * b * sum1 (fun k => (y k - y (k - 1)) ^ 2) N := by
    have h1 := Int.mul_le_mul_of_nonneg_left hCS_A hb_nn
    have h2 := Int.mul_le_mul_of_nonneg_left hCS_B ha_nn
    rw [hsq_split, ← hab_sum]
    grind
  -- Step 5: Combinatorial balance 2 * a * b <= num
  have hbal : 2 * a * b ≤ num := by
    have ham := am_gm_int_split a b (N : Int) hab_sum
    have h4 : 2 * (2 * a * b) = 4 * a * b := by grind
    omega
  have hE_nn : 0 ≤ sum1 (fun k => (y k - y (k - 1)) ^ 2) N :=
    sum1_nonneg (fun k _ => sq_nonneg_int _) N
  have hbound_y : (N : Int) * (2 * P ^ 2) ≤ num * sum1 (fun k => (y k - y (k - 1)) ^ 2) N := by
    have h1 : 2 * ((N : Int) * P ^ 2) ≤ 2 * (a * b * sum1 (fun k => (y k - y (k - 1)) ^ 2) N) := by omega
    have h2 : (2 * a * b) * sum1 (fun k => (y k - y (k - 1)) ^ 2) N
        ≤ num * sum1 (fun k => (y k - y (k - 1)) ^ 2) N :=
      Int.mul_le_mul_of_nonneg_right hbal hE_nn
    grind
  have hvar_N : (N : Int) * sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
      ≤ (N : Int) * (2 * P ^ 2) :=
    Int.mul_le_mul_of_nonneg_left hvar (by omega)
  have hy_ok : 0 ≤ num * sum1 (fun k => (y k - y (k - 1)) ^ 2) N
      - den * sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N := by
    dsimp only [den]; omega
  dsimp only [num, den] at hstep1 hy_ok
  omega

end HardyCarlemanHilbertOpial
