module

public import OvoidCphfCa.TangentSherwood

/-!
# Full Centralizer Rationality & Two-Orbit Singer Equivariance at Strength 6

This module formalizes the algebraic theory of two-orbit Singer `CPHF(2; 2q + 2, q, 6)` arrays
along normal rational curves in `PG(5, q)` (generalizing Bai 2026):
1. `centralizer_reciprocal_hermitian`: Over any commutative ring `E` with an involutive ring
   endomorphism `conj : E →+* E` (modeling `Gal(𝔽_{q^2}/𝔽_q)`), for every norm-1 element `u`
   (`u * conj u = 1`), every norm-1 centralizer scalar `c` (`c * conj c = 1`), and arbitrary
   `d₁, d₂ ∈ E`, the centralizer-twisted moment vector
   `w(u) = (1, d₁*u, d₂*u^2, c*conj(d₂)*u^3, c*conj(d₁)*u^4, c*u^5)`
   satisfies the exact Hermitian-reciprocal law `c * u^5 * conj(w_m) = w_{5 - m}` for all
   `0 ≤ m ≤ 5`.
2. `hilbert90_trace_descent_fixed`: Scaling `w(u)` by any Hilbert-90 witness `α` satisfying
   `conj α = (c * u^5) * α` makes `v_m = α * w_m` satisfy `conj(v_m) = v_{5 - m}`, so every
   paired trace coordinate `v_m + v_{5 - m}` and `ω * v_m + conj(ω) * v_{5 - m}` is fixed by `conj`
   (i.e. lies in the base field `𝔽_q`).
3. `equivariant_row_det_ne_zero_iff`: If a row `R : Fin k → Fin t → F` is equivariant under a
   column permutation `π : Equiv.Perm (Fin k)` via an invertible matrix `S` (`S.det ≠ 0`) and
   nonzero column scalars `scale`, then nonsingularity on `cols` is equivalent to nonsingularity on
   `cols.trans π.toEmbedding`.
-/

@[expose] public section

namespace OvoidCphfCa

open scoped BigOperators Matrix

/-- The 6-dimensional centralizer-twisted normal-rational-curve vector
`w(u) = (1, d₁*u, d₂*u^2, c*conj(d₂)*u^3, c*conj(d₁)*u^4, c*u^5)`. -/
def centralizerMomentVec {E : Type*} [CommRing E] (conj : E →+* E)
    (c d₁ d₂ u : E) : Fin 6 → E
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => d₁ * u
  | ⟨2, _⟩ => d₂ * u ^ 2
  | ⟨3, _⟩ => c * conj d₂ * u ^ 3
  | ⟨4, _⟩ => c * conj d₁ * u ^ 4
  | ⟨5, _⟩ => c * u ^ 5

/-- Order-reversing involution `m ↦ 5 - m` on `Fin 6`. -/
def revFin6 (m : Fin 6) : Fin 6 :=
  ⟨5 - m.val, by omega⟩

/-- **Theorem 4.1 (Full Centralizer Reciprocal Hermitian Identity)**:
Whenever `u * conj u = 1` and `c * conj c = 1` under an involutive ring endomorphism `conj`,
every coordinate `m : Fin 6` of `centralizerMomentVec conj c d₁ d₂ u` satisfies
`c * u^5 * conj (w m) = w (5 - m)`. -/
theorem centralizer_reciprocal_hermitian {E : Type*} [CommRing E]
    (conj : E →+* E) (hinv : ∀ z : E, conj (conj z) = z)
    {c u : E} (hc : c * conj c = 1) (hu : u * conj u = 1) (d₁ d₂ : E) (m : Fin 6) :
    c * u ^ 5 * conj (centralizerMomentVec conj c d₁ d₂ u m) =
      centralizerMomentVec conj c d₁ d₂ u (revFin6 m) := by
  fin_cases m
  · -- m = 0
    dsimp [centralizerMomentVec, revFin6]
    rw [map_one, mul_one]
  · -- m = 1
    dsimp [centralizerMomentVec, revFin6]
    rw [map_mul]
    calc
      c * u ^ 5 * (conj d₁ * conj u)
        = c * conj d₁ * u ^ 4 * (u * conj u) := by ring
      _ = c * conj d₁ * u ^ 4 := by rw [hu, mul_one]
  · -- m = 2
    dsimp [centralizerMomentVec, revFin6]
    rw [map_mul, map_pow]
    calc
      c * u ^ 5 * (conj d₂ * conj u ^ 2)
        = c * conj d₂ * u ^ 3 * (u * conj u) ^ 2 := by ring
      _ = c * conj d₂ * u ^ 3 := by rw [hu, one_pow, mul_one]
  · -- m = 3
    dsimp [centralizerMomentVec, revFin6]
    rw [map_mul, map_mul, map_pow, hinv]
    calc
      c * u ^ 5 * (conj c * d₂ * conj u ^ 3)
        = (c * conj c) * d₂ * u ^ 2 * (u * conj u) ^ 3 := by ring
      _ = d₂ * u ^ 2 := by rw [hc, hu, one_pow, one_mul, mul_one]
  · -- m = 4
    dsimp [centralizerMomentVec, revFin6]
    rw [map_mul, map_mul, map_pow, hinv]
    calc
      c * u ^ 5 * (conj c * d₁ * conj u ^ 4)
        = (c * conj c) * d₁ * u * (u * conj u) ^ 4 := by ring
      _ = d₁ * u := by rw [hc, hu, one_pow, one_mul, mul_one]
  · -- m = 5
    dsimp [centralizerMomentVec, revFin6]
    rw [map_mul, map_pow]
    calc
      c * u ^ 5 * (conj c * conj u ^ 5)
        = (c * conj c) * (u * conj u) ^ 5 := by ring
      _ = 1 := by rw [hc, hu, one_pow, mul_one]

/-- **Hilbert-90 Trace Descent to the Base Field**:
Given `α : E` with `conj α = (c * u^5) * α`, the scaled vector `v m = α * w m` satisfies
`conj (v m) = v (5 - m)`, and every paired trace coordinate `v m + v (5 - m)` and
`ω * v m + conj ω * v (5 - m)` is fixed by `conj` (hence `𝔽_q`-rational). -/
theorem hilbert90_trace_descent_fixed {E : Type*} [CommRing E]
    (conj : E →+* E) (hinv : ∀ z : E, conj (conj z) = z)
    {c u α : E} (hc : c * conj c = 1) (hu : u * conj u = 1)
    (hα : conj α = c * u ^ 5 * α) (d₁ d₂ ω : E) (m : Fin 6) :
    let v : Fin 6 → E := fun i => α * centralizerMomentVec conj c d₁ d₂ u i
    conj (v m) = v (revFin6 m) ∧
    conj (v m + v (revFin6 m)) = v m + v (revFin6 m) ∧
    conj (ω * v m + conj ω * v (revFin6 m)) = ω * v m + conj ω * v (revFin6 m) := by
  set v : Fin 6 → E := fun i => α * centralizerMomentVec conj c d₁ d₂ u i
  have hv_symm : ∀ i : Fin 6, conj (v i) = v (revFin6 i) := by
    intro i
    dsimp [v]
    rw [map_mul, hα]
    calc
      c * u ^ 5 * α * conj (centralizerMomentVec conj c d₁ d₂ u i)
        = α * (c * u ^ 5 * conj (centralizerMomentVec conj c d₁ d₂ u i)) := by ring
      _ = α * centralizerMomentVec conj c d₁ d₂ u (revFin6 i) := by
          rw [centralizer_reciprocal_hermitian conj hinv hc hu d₁ d₂ i]
  have hrev_inv : revFin6 (revFin6 m) = m := by
    ext
    dsimp [revFin6]
    omega
  refine ⟨hv_symm m, ?_, ?_⟩
  · rw [map_add, hv_symm m, hv_symm (revFin6 m), hrev_inv, add_comm]
  · rw [map_add, map_mul conj ω (v m), map_mul conj (conj ω) (v (revFin6 m)),
      hinv ω, hv_symm m, hv_symm (revFin6 m), hrev_inv, add_comm]

/-- **Equivariant Orbit Invariance of Row Determinants**:
If applying a column permutation `π` to a single row `R : Fin k → Fin t → F` coincides with a
`GL(t, F)` transformation `S` (`S.det ≠ 0`) and nonzero column scalars `scale`, then `R` has
nonzero determinant on `cols` if and only if it has nonzero determinant on `cols.trans π.toEmbedding`. -/
theorem equivariant_row_det_ne_zero_iff {F : Type*} [Field F] [DecidableEq F] {k t : ℕ}
    (R : Fin k → Fin t → F) (π : Equiv.Perm (Fin k))
    (S : Matrix (Fin t) (Fin t) F) (hS : S.det ≠ 0)
    (scale : Fin k → F) (hscale : ∀ j : Fin k, scale j ≠ 0)
    (hEquiv : ∀ (j : Fin k) (m : Fin t), R (π j) m = scale j * ∑ r : Fin t, S m r * R j r)
    (cols : Fin t ↪ Fin k) :
    (cphfSubmatrix (fun _ : Fin 1 => R) 0 (cols.trans π.toEmbedding)).det ≠ 0 ↔
      (cphfSubmatrix (fun _ : Fin 1 => R) 0 cols).det ≠ 0 := by
  let C1 : Fin 1 → Fin k → Fin t → F := fun _ => R
  have hSub :
      cphfSubmatrix C1 0 (cols.trans π.toEmbedding) =
        cphfSubmatrix (gaugeTransform C1 (fun _ => S) (fun _ => scale)) 0 cols := by
    ext i m
    simp [cphfSubmatrix, gaugeTransform, C1, hEquiv (cols i) m]
  rw [hSub, cphfSubmatrix_gaugeTransform, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_transpose]
  have hdiag : (∏ i : Fin t, scale (cols i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hscale (cols i)
  constructor
  · intro hne hzero
    rw [hzero, mul_zero, zero_mul] at hne
    exact hne rfl
  · intro hne
    exact mul_ne_zero (mul_ne_zero hdiag hne) hS

/-- **Projective Centralizer Eigenvalue-Interval Rigidity (`q + 1 > 6`, i.e., `q ≥ 7`)**:
In `ℤ_N` with `N > 6` (`N = q + 1`), the 6-element contiguous exponent set `{0, 1, 2, 3, 4, 5}`
cannot be invariant under any nontrivial shift `x ↦ (x + k) mod N` (`0 < k < N`). Hence any
`M ∈ PGL(6, q^2)` satisfying `M S_μ M⁻¹ = λ S_μ` (`λ = μ^k`) has `k = 0` (`λ = 1`) and must be
diagonal whenever `q ≥ 7`. -/
theorem contiguous6_shift_invariant_imp_zero {N k : ℕ} (hN : 6 < N) (hk : k < N)
    (hinv : ∀ x : ℕ, x < 6 → (x + k) % N < 6) : k = 0 := by
  by_contra hkne
  by_cases hle : 5 + k < N
  · have h5 := hinv 5 (by omega)
    rw [Nat.mod_eq_of_lt hle] at h5
    omega
  · have hxlt : N - 1 - k < 6 := by omega
    have hx := hinv (N - 1 - k) hxlt
    have hsum : N - 1 - k + k = N - 1 := by omega
    rw [hsum, Nat.mod_eq_of_lt (by omega)] at hx
    omega

end OvoidCphfCa
