import HardyCarlemanHilbertOpial

-- 1:1 Axiom Audit of All 26 Public Theorems in HardyCarlemanHilbertOpial

-- Section 2: Carleman-Redheffer & (1+1/x)^x Pade Envelope (Theorems 1-5)
#print axioms HardyCarlemanHilbertOpial.carleman_weight_prod
#print axioms HardyCarlemanHilbertOpial.carleman_telescoping_identity
#print axioms HardyCarlemanHilbertOpial.carleman_pade_upper_concavity_poly
#print axioms HardyCarlemanHilbertOpial.carleman_pade_lower_convexity_poly
#print axioms HardyCarlemanHilbertOpial.carleman_pade_sandwich_ordering

-- Section 3: Discrete Hardy L^2 Deficit, Forward Wallis Extremal & Gram Inverses (Theorems 6-12)
#print axioms HardyCarlemanHilbertOpial.hardy_deficit_step_identity
#print axioms HardyCarlemanHilbertOpial.hardy_finite_deficit_identity
#print axioms HardyCarlemanHilbertOpial.hardy_strengthened_inequality
#print axioms HardyCarlemanHilbertOpial.hardy_wallis_extremal_zero_squares
#print axioms HardyCarlemanHilbertOpial.hardy_gram_inverse_tridiagonal_check
#print axioms HardyCarlemanHilbertOpial.copson_gram_inverse_tridiagonal_check
#print axioms HardyCarlemanHilbertOpial.hardy_copson_inverse_trace_closed_form

-- Section 4: Discrete Copson Dual L^2 Deficit & Reciprocal Wallis Extremal (Theorems 13-16)
#print axioms HardyCarlemanHilbertOpial.copson_deficit_step_identity
#print axioms HardyCarlemanHilbertOpial.copson_finite_deficit_identity
#print axioms HardyCarlemanHilbertOpial.copson_strengthened_inequality
#print axioms HardyCarlemanHilbertOpial.copson_reciprocal_wallis_zero_squares

-- Section 5: Hilbert Matrix Schur-Midpoint, Inverse Sum = N^2 & Cauchy Step (Theorems 17-21)
#print axioms HardyCarlemanHilbertOpial.hilbert_schur_bilinear_deficit
#print axioms HardyCarlemanHilbertOpial.hilbert_midpoint_convexity_numer
#print axioms HardyCarlemanHilbertOpial.hilbert_inverse_row_sum_squares
#print axioms HardyCarlemanHilbertOpial.hilbert_odd_sum_equals_n_sq
#print axioms HardyCarlemanHilbertOpial.hilbert_cauchy_det_step_and_diag

-- Section 6: Discrete Opial-Beesack-Lasota 1-Endpoint & Sharp Even/Odd 2-Endpoint (Theorems 22-26)
#print axioms HardyCarlemanHilbertOpial.opial_1end_right_deficit
#print axioms HardyCarlemanHilbertOpial.opial_1end_left_deficit
#print axioms HardyCarlemanHilbertOpial.opial_1end_midpoint_deficit
#print axioms HardyCarlemanHilbertOpial.opial_2end_sign_flip_reduction
#print axioms HardyCarlemanHilbertOpial.opial_2end_sharp_midpoint_theorem
