import OvoidCphfCa

/-!
# Automated Kernel Axiom Verification Script

Run via:
```bash
lake env lean scripts/verify_axioms.lean
```
Every declaration below must depend solely on Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom `axiom`s.
-/

-- Module 1 (`OvoidCphfCa.Basic`): Covering Arrays, CPHF Expansion, Sherwood Expansion & Symbol Fusion
#print axioms OvoidCphfCa.isCoveringArray_iff_lambda_one
#print axioms OvoidCphfCa.IsCoveringArray.mono_cols
#print axioms OvoidCphfCa.cphf_to_ca
#print axioms OvoidCphfCa.sherwood_cphf_to_ca
#print axioms OvoidCphfCa.ca_symbol_fusion
#print axioms OvoidCphfCa.ca_symbol_fusion_iter

-- Module 2 (`OvoidCphfCa.TangentSherwood`): Gauge Invariance & Tangent-Plane Sherwoodization
#print axioms OvoidCphfCa.isCPHF_gauge_transform
#print axioms OvoidCphfCa.avoiding_hyperplane_to_sherwood
#print axioms OvoidCphfCa.ellipticOvoid_tangent_ne_zero
#print axioms OvoidCphfCa.proper_ovoid_cphf4_to_fused_ca
#print axioms OvoidCphfCa.punctured_ovoid_acm_to_sherwood_ca

-- Module 3 (`OvoidCphfCa.QuadricOvoid`): Char-2 Quadric Pullback & Odd-q Coset-Affine Singer Maps
#print axioms OvoidCphfCa.coprime_two_pow_succ_sq_succ
#print axioms OvoidCphfCa.two_pow_succ_mul_bijective
#print axioms OvoidCphfCa.frob_coset_identity
#print axioms OvoidCphfCa.ebert_quadric_plane_conic_reduction
#print axioms OvoidCphfCa.ebert_conic_pullback_nonvanishing
#print axioms OvoidCphfCa.quartic_conic_pullback_roots_le_four
#print axioms OvoidCphfCa.odd_sq_succ_antipodal_fixed
#print axioms OvoidCphfCa.coprime_two_half_odd_sq_succ
#print axioms OvoidCphfCa.cosetAffineEquiv
#print axioms OvoidCphfCa.cosetAffine_shift_equivariant
#print axioms OvoidCphfCa.cosetAffine_flip_no_fixed_points
#print axioms OvoidCphfCa.cosetAffine_shear_moves_odd_origin

-- Module 4 (`OvoidCphfCa.CentralizerSinger`): Full Centralizer Rationality & Two-Orbit Equivariance
#print axioms OvoidCphfCa.centralizer_reciprocal_hermitian
#print axioms OvoidCphfCa.hilbert90_trace_descent_fixed
#print axioms OvoidCphfCa.equivariant_row_det_ne_zero_iff
#print axioms OvoidCphfCa.contiguous6_shift_invariant_imp_zero

-- Module 5 (`OvoidCphfCa.CertifiedWitnesses`): Pure-Kernel Certified Witnesses (ACM(3,5), SCPHF(3;25,5,4), SCPHF(2;12,5,6))
#print axioms OvoidCphfCa.allChoose4_sound
#print axioms OvoidCphfCa.allChoose6_sound
#print axioms OvoidCphfCa.acm3_q5_isCPHF
#print axioms OvoidCphfCa.ca_1873_4_26_5_exists
#print axioms OvoidCphfCa.scphf3_q5_k25_isCPHF
#print axioms OvoidCphfCa.scphf3_q5_k25_isSherwood
#print axioms OvoidCphfCa.ca_1865_4_25_5_exists
#print axioms OvoidCphfCa.ca_1863_4_25_4_exists
#print axioms OvoidCphfCa.scphf2_q5_k12_t6_isCPHF
#print axioms OvoidCphfCa.scphf2_q5_k12_t6_isSherwood
#print axioms OvoidCphfCa.ca_31245_6_12_5_exists
