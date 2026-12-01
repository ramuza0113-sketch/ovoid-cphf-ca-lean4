# Formal Verification of Ovoid Covering Perfect Hash Families, Tangent-Plane Sherwoodization, and Covering Arrays (`Lean 4` + `Mathlib`)

**Author:** Katsutoshi Hashimoto (Independent Researcher, Kyoto, Japan; ORCID: [`0009-0009-8292-5085`](https://orcid.org/0009-0009-8292-5085))  
**Toolchain:** `leanprover/lean4:v4.35.0` + `Mathlib v4.35.0`  
**Verification Standard:** `0 sorry`, `0 custom axioms`, `0 Lean.ofReduceBool` (`0 native_decide`), `0 compiler warnings`  
**Zenodo Software DOI (`v1.0.0`):** [`10.5281/zenodo.24707684`](https://doi.org/10.5281/zenodo.24707684) (Concept DOI: [`10.5281/zenodo.24707683`](https://doi.org/10.5281/zenodo.24707683))  
**Accompanying Preprint DOI (`v1.0.1`):** [`10.5281/zenodo.24711136`](https://doi.org/10.5281/zenodo.24711136) (Concept DOI: [`10.5281/zenodo.24707784`](https://doi.org/10.5281/zenodo.24707784))  
**`coveringarraytools.org` Certificate Contribution:** [`chrispbsmolen/ca-tools#140`](https://github.com/chrispbsmolen/ca-tools/pull/140)

This repository provides a complete, self-contained `Lean 4` formalization and independent computational witness archive accompanying the paper:

> **Tangent-Plane Sherwoodization, Coset-Affine Singer Ovoids, and Covering Perfect Hash Families**

## Module Structure and Verified Theorems

| Module | Paper Counterpart | Main Verified Declarations |
| :--- | :--- | :--- |
| `OvoidCphfCa/Basic.lean` | Section 2 | Covering arrays (`IsCoveringArray`, `IsCoveringArrayLambda`), covering perfect hash families (`IsCPHF`, `IsCPHFLambda`), Sherwood normal form (`IsSherwood`), CPHF-to-CA expansion (`cphf_to_ca`), Sherwood CPHF-to-CA expansion (`sherwood_cphf_to_ca`), and symbol fusion (`ca_symbol_fusion`, `ca_symbol_fusion_iter`). |
| `OvoidCphfCa/TangentSherwood.lean` | Section 3 (Theorems 3.1--3.3) | Row-`GL(t, F)` and projective-column gauge invariance (`isCPHF_gauge_transform`), constructive invertible matrix completion (`completeFirstRow`), general hyperplane-avoidance Sherwoodization (`avoiding_hyperplane_to_sherwood`), characteristic-free Barlotti--Panella tangent-plane uniqueness on elliptic-quadric ovoids (`ellipticOvoid_tangent_ne_zero`), proper sub-ovoid Sherwoodization with symbol fusion (`proper_ovoid_cphf4_to_fused_ca`), and single-column puncturing of full-ovoid `ACM(n, q)` families (`punctured_ovoid_acm_to_sherwood_ca`). |
| `OvoidCphfCa/QuadricOvoid.lean` | Section 4 (Theorems 4.1--4.3) | Characteristic-2 Bezout coprimality `gcd(2^h + 1, (2^h)^2 + 1) = 1` and explicit closed-form inverse (`coprime_two_pow_succ_sq_succ`, `two_pow_succ_mul_bijective`), Frobenius coset identity (`frob_coset_identity`), Ebert quadric plane-conic reduction, non-vanishing pullback, and quartic root bound (`ebert_quadric_plane_conic_reduction`, `ebert_conic_pullback_nonvanishing`, `quartic_conic_pullback_roots_le_four`), odd-`q` antipodal fixed-point obstruction (`odd_sq_succ_antipodal_fixed`), and Chinese Remainder coset-affine Singer bijections with `ZMod k₀`-shift equivariance, odd-coset shear displacement, and zero fixed points (`oddOvoidCRTEquiv`, `cosetAffineEquiv`, `cosetAffine_shift_equivariant`, `cosetAffine_shear_moves_odd_origin`, `cosetAffine_flip_no_fixed_points`). |
| `OvoidCphfCa/CentralizerSinger.lean` | Section 5 (Theorem 5.1) | Full centralizer reciprocal Hermitian identity along normal rational curves in `PG(5, q)` (`centralizer_reciprocal_hermitian`), Hilbert-90 trace descent to the base field (`hilbert90_trace_descent_fixed`), projective centralizer interval rigidity for `q >= 7` (`contiguous6_shift_invariant_imp_zero`), and equivariant orbit invariance of submatrix determinants (`equivariant_row_det_ne_zero_iff`). |
| `OvoidCphfCa/CertifiedWitnesses.lean` | Sections 4--6 | Zero-allocation sublist combinators (`allChoose1_sound` .. `allChoose6_sound`), subtraction-free `Nat` Laplace determinant evaluators (`det4NatMod5Nz_sound`, `det6NatMod5Nz_sound`), and pure-kernel (`by decide`) proofs of full-ovoid `ACM(3, 5)` (`acm3_q5_isCPHF`, `ca_1873_4_26_5_exists`), punctured Sherwood `SCPHF(3; 25, 5, 4)` (`scphf3_q5_k25_isCPHF`, `scphf3_q5_k25_isSherwood`, `ca_1865_4_25_5_exists`, `ca_1863_4_25_4_exists`), and strength-6 `SCPHF(2; 12, 5, 6)` (`scphf2_q5_k12_t6_isCPHF`, `scphf2_q5_k12_t6_isSherwood`, `ca_31245_6_12_5_exists`). |

## Witness Archive (`artifacts/`)

- `artifacts/witnesses/*.npz`: Complete explicit permutation / sub-ovoid witnesses for `ACM(3, q)` ($q \in \{5, 7\}$), `ACM(4, q)` ($q \in \{8, 9, 11, 13, 16, 17, 19, 23, 25\}$), and extended 3-row sub-ovoid `SCPHF(3; k_3, q, 4)` ($q \in \{8, 9, 11, 13, 16\}$).
- `artifacts/world_records_verified.json`: Summary of all 56 non-dominated new upper bounds on $\mathrm{CAN}(4, k, v)$ ($6 \le v \le 25$) and 156 improved $(t, k, v)$ entries relative to the `coveringarraytools.org` (`ca-tools`) tables as of 2026-11-30.
- `artifacts/verify_all_ovoid_records.py`: Standalone Python verifier checking all concyclic 4-subsets of every witness in `artifacts/witnesses/`.

## Reproducing the Build and Axiom Audit

```bash
lake exe cache get   # Download precompiled Mathlib v4.35.0 cache
lake build           # Build all 5 modules (0 warnings, 0 errors)
lake env lean scripts/verify_axioms.lean
python artifacts/verify_all_ovoid_records.py
```
