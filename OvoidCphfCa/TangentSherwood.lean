module

public import OvoidCphfCa.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Gauge Invariance, Hyperplane-Avoidance Sherwoodization, and Ovoid Tangent Planes

This module formalizes the geometric Sherwoodization mechanism at the core of the paper:
1. `isCPHF_gauge_transform`: Row-wise `GL(t, F)` transformations and nonzero column rescalings
   preserve `IsCPHF`.
2. `completeFirstRow`: Constructive completion of any nonzero linear functional
   `φ : Fin (s + 1) → F` to an invertible `(s + 1) × (s + 1)` matrix with first row `φ`.
3. `avoiding_hyperplane_to_sherwood`: Any `CPHF(n; k, q, s + 1)` in which each row avoids at least
   one linear hyperplane transforms constructively into a Sherwood `SCPHF(n; k, q, s + 1)`.
4. `ellipticOvoid_tangent_ne_zero` & `proper_ovoid_to_sherwood_ca`: Over any field `F` equipped
   with an anisotropic binary quadratic form `N(a, b) = a^2 + u*a*b + w*b^2` (covering both odd and
   even characteristic finite fields), the tangent plane at every point `P` of the elliptic-quadric
   ovoid `O = { [1:a:b:N(a,b)] } ∪ { [0:0:0:1] }` meets `O` solely at `P`. Consequently, every
   proper sub-ovoid `CPHF` (and every single-column puncturing of a full-ovoid `ACM(n, q)`)
   Sherwoodizes to produce `CA(n*(q^4 - q) + q; 4, k, q)` and symbol-fused
   `CA(n*(q^4 - q) + q - 2*j; 4, k, q - j)`.
-/

@[expose] public section

namespace OvoidCphfCa

open scoped BigOperators Matrix

/-- Row-wise `GL(t, F)` change of basis and column-wise projective rescaling of a vector array. -/
def gaugeTransform {F : Type*} [CommRing F] {n k t : ℕ}
    (C : Fin n → Fin k → Fin t → F)
    (G : Fin n → Matrix (Fin t) (Fin t) F)
    (scale : Fin n → Fin k → F) : Fin n → Fin k → Fin t → F :=
  fun l j m => scale l j * ∑ r : Fin t, G l m r * C l j r

lemma cphfSubmatrix_gaugeTransform {F : Type*} [CommRing F] [DecidableEq F] {n k t : ℕ}
    (C : Fin n → Fin k → Fin t → F)
    (G : Fin n → Matrix (Fin t) (Fin t) F)
    (scale : Fin n → Fin k → F)
    (l : Fin n) (cols : Fin t → Fin k) :
    cphfSubmatrix (gaugeTransform C G scale) l cols =
      Matrix.diagonal (fun i => scale l (cols i)) * cphfSubmatrix C l cols * (G l)ᵀ := by
  ext i m
  simp only [cphfSubmatrix, gaugeTransform, Matrix.of_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_left_comm, mul_comm]
  · intro b _ hb
    simp [hb.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Projective-Column & Row-`GL(t, F)` Gauge Invariance**: Transforming each row `l` by an
invertible matrix `G l` (`(G l).det ≠ 0`) and nonzero column scalars preserves `IsCPHF`. -/
theorem isCPHF_gauge_transform {F : Type*} [Field F] [DecidableEq F] {n k t : ℕ}
    {C : Fin n → Fin k → Fin t → F} (hC : IsCPHF F n k t C)
    (G : Fin n → Matrix (Fin t) (Fin t) F) (hG : ∀ l : Fin n, (G l).det ≠ 0)
    (scale : Fin n → Fin k → F) (hscale : ∀ (l : Fin n) (j : Fin k), scale l j ≠ 0) :
    IsCPHF F n k t (gaugeTransform C G scale) := by
  intro cols
  obtain ⟨l, hl⟩ := hC cols
  refine ⟨l, ?_⟩
  rw [cphfSubmatrix_gaugeTransform, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_transpose]
  have hdiag : (∏ i : Fin t, scale l (cols i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hscale l (cols i)
  exact mul_ne_zero (mul_ne_zero hdiag hl) (hG l)

/-- Constructive completion of a nonzero vector `φ : Fin (s + 1) → F` (with `φ r₀ ≠ 0`) to a
nonsingular `(s + 1) × (s + 1)` matrix whose row `0` equals `φ`. -/
def completeFirstRow {F : Type*} [CommRing F] {s : ℕ}
    (φ : Fin (s + 1) → F) (r₀ : Fin (s + 1)) : Matrix (Fin (s + 1)) (Fin (s + 1)) F :=
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 r₀
  let U : Matrix (Fin (s + 1)) (Fin (s + 1)) F :=
    Matrix.of fun i j => if i = 0 then φ (σ j) else if i = j then 1 else 0
  let P : Matrix (Fin (s + 1)) (Fin (s + 1)) F :=
    Matrix.of fun j r => if σ j = r then 1 else 0
  U * P

lemma completeFirstRow_row_zero {F : Type*} [CommRing F] {s : ℕ}
    (φ : Fin (s + 1) → F) (r₀ : Fin (s + 1)) (r : Fin (s + 1)) :
    completeFirstRow φ r₀ 0 r = φ r := by
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 r₀
  simp only [completeFirstRow, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte]
  rw [Finset.sum_eq_single (σ r)]
  · have hinv : σ (σ r) = r := Equiv.swap_apply_self 0 r₀ r
    simp [σ, hinv]
  · intro j _ hj
    have hne : ¬ (σ j = r) := by
      intro heq
      apply hj
      have := congr_arg σ heq
      simpa [σ] using this
    simp [σ, hne]
  · intro hmem
    exact absurd (Finset.mem_univ (σ r)) hmem

lemma completeFirstRow_det_ne_zero {F : Type*} [Field F] {s : ℕ}
    (φ : Fin (s + 1) → F) (r₀ : Fin (s + 1)) (hφ : φ r₀ ≠ 0) :
    (completeFirstRow φ r₀).det ≠ 0 := by
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 r₀
  let U : Matrix (Fin (s + 1)) (Fin (s + 1)) F :=
    Matrix.of fun i j => if i = 0 then φ (σ j) else if i = j then 1 else 0
  let P : Matrix (Fin (s + 1)) (Fin (s + 1)) F :=
    Matrix.of fun j r => if σ j = r then 1 else 0
  change (U * P).det ≠ 0
  rw [Matrix.det_mul]
  have hU_tri : U.IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      exact Nat.not_lt_zero j.val hij
    have hij_ne : i ≠ j := ne_of_gt hij
    simp [U, hi0, hij_ne]
  have hU_det : U.det = φ r₀ := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_succ]
    have h0 : U 0 0 = φ r₀ := by simp [U, σ]
    have htail : (∏ x : Fin s, U x.succ x.succ) = 1 := by
      refine Finset.prod_eq_one fun x _ => ?_
      simp [U, Fin.succ_ne_zero]
    rw [h0, htail, mul_one]
  have hPP : P * P = 1 := by
    ext i k
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte, one_mul]
      have hinv : σ (σ i) = k ↔ i = k := by
        rw [Equiv.swap_apply_self]
      simp [σ]
    · intro j _ hj
      have hne : σ i ≠ j := hj.symm
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ (σ i)) hmem
  have hP_det : P.det ≠ 0 := by
    intro h0
    have h1 : (P * P).det = (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) F).det :=
      congr_arg Matrix.det hPP
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [hU_det]
  exact mul_ne_zero hφ hP_det

/-- **Hyperplane-Avoidance Sherwoodization Theorem**: Any `CPHF(n; k, q, s + 1)` over a field `F`
in which each row `l` avoids at least one linear hyperplane `φ l · v = 0` transforms
constructively into a Sherwood `SCPHF(n; k, q, s + 1)`. -/
theorem avoiding_hyperplane_to_sherwood {F : Type*} [Field F] [DecidableEq F] {n k s : ℕ}
    {C : Fin n → Fin k → Fin (s + 1) → F} (hC : IsCPHF F n k (s + 1) C)
    (φ : Fin n → Fin (s + 1) → F)
    (r₀ : Fin n → Fin (s + 1)) (hφ_nz : ∀ l : Fin n, φ l (r₀ l) ≠ 0)
    (hAvoid : ∀ (l : Fin n) (j : Fin k), (∑ r : Fin (s + 1), φ l r * C l j r) ≠ 0) :
    ∃ C' : Fin n → Fin k → Fin (s + 1) → F,
      IsCPHF F n k (s + 1) C' ∧ IsSherwood C' := by
  let G : Fin n → Matrix (Fin (s + 1)) (Fin (s + 1)) F :=
    fun l => completeFirstRow (φ l) (r₀ l)
  let scale : Fin n → Fin k → F :=
    fun l j => (∑ r : Fin (s + 1), φ l r * C l j r)⁻¹
  have hG : ∀ l : Fin n, (G l).det ≠ 0 :=
    fun l => completeFirstRow_det_ne_zero (φ l) (r₀ l) (hφ_nz l)
  have hscale : ∀ (l : Fin n) (j : Fin k), scale l j ≠ 0 :=
    fun l j => inv_ne_zero (hAvoid l j)
  refine ⟨gaugeTransform C G scale, isCPHF_gauge_transform hC G hG scale hscale, ?_⟩
  intro l j
  simp only [gaugeTransform, scale, G]
  have hsum : (∑ r : Fin (s + 1), completeFirstRow (φ l) (r₀ l) 0 r * C l j r) =
      ∑ r : Fin (s + 1), φ l r * C l j r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [completeFirstRow_row_zero]
  rw [hsum]
  exact inv_mul_cancel₀ (hAvoid l j)

/-- Standard affine-plus-infinity parameterization of an elliptic-quadric ovoid in `PG(3, F)`
associated with a binary quadratic form `N(a, b) = a^2 + u*a*b + w*b^2`. -/
def ellipticOvoidPt {F : Type*} [CommRing F] (u w : F) : Option (F × F) → (Fin 4 → F)
  | none => ![0, 0, 0, 1]
  | some (a, b) => ![1, a, b, a ^ 2 + u * a * b + w * b ^ 2]

/-- Explicit tangent-plane linear functional `T_P(O)` at any point `P : Option (F × F)` of the
elliptic-quadric ovoid, valid in ALL characteristics (both odd and characteristic 2). -/
def ellipticOvoidTangent {F : Type*} [CommRing F] (u w : F) : Option (F × F) → (Fin 4 → F)
  | none => ![1, 0, 0, 0]
  | some (a₀, b₀) =>
      ![a₀ ^ 2 + u * a₀ * b₀ + w * b₀ ^ 2, -(2 * a₀ + u * b₀), -(u * a₀ + 2 * w * b₀), 1]

/-- Distinguished nonzero coordinate index of `ellipticOvoidTangent`. -/
def ellipticOvoidTangentNzIdx {F : Type*} : Option (F × F) → Fin 4
  | none => 0
  | some _ => 3

lemma ellipticOvoidTangent_nz {F : Type*} [Field F] (u w : F) (P : Option (F × F)) :
    ellipticOvoidTangent u w P (ellipticOvoidTangentNzIdx P) ≠ 0 := by
  cases P with
  | none => simp [ellipticOvoidTangent, ellipticOvoidTangentNzIdx]
  | some p => simp [ellipticOvoidTangent, ellipticOvoidTangentNzIdx]

/-- **Barlotti--Panella Tangent-Plane Uniqueness Identity (Characteristic-Free)**:
If `a^2 + u*a*b + w*b^2` is anisotropic (`a^2 + u*a*b + w*b^2 = 0 → a = 0 ∧ b = 0`), then for any
two distinct ovoid parameter points `P ≠ Q`, the tangent functional at `P` is strictly nonzero at `Q`. -/
theorem ellipticOvoid_tangent_ne_zero {F : Type*} [Field F] (u w : F)
    (hAniso : ∀ x y : F, x ^ 2 + u * x * y + w * y ^ 2 = 0 → x = 0 ∧ y = 0)
    {P Q : Option (F × F)} (hne : Q ≠ P) :
    (∑ r : Fin 4, ellipticOvoidTangent u w P r * ellipticOvoidPt u w Q r) ≠ 0 := by
  cases P with
  | none =>
    cases Q with
    | none => exact absurd rfl hne
    | some q =>
      rcases q with ⟨a, b⟩
      simp [Fin.sum_univ_four, ellipticOvoidTangent, ellipticOvoidPt]
  | some p =>
    rcases p with ⟨a₀, b₀⟩
    cases Q with
    | none =>
      simp [Fin.sum_univ_four, ellipticOvoidTangent, ellipticOvoidPt]
    | some q =>
      rcases q with ⟨a, b⟩
      have hpoly :
          (∑ r : Fin 4,
            ellipticOvoidTangent u w (some (a₀, b₀)) r * ellipticOvoidPt u w (some (a, b)) r) =
            (a - a₀) ^ 2 + u * (a - a₀) * (b - b₀) + w * (b - b₀) ^ 2 := by
        simp only [Fin.sum_univ_four, ellipticOvoidTangent, ellipticOvoidPt,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hpoly]
      intro hzero
      obtain ⟨ha, hb⟩ := hAniso (a - a₀) (b - b₀) hzero
      apply hne
      rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]

/-- **Theorem 3.1 (Proper Sub-Ovoid Sherwoodization & Symbol-Fused CA Family)**:
Let `idx : Fin n → Fin k → Option (F × F)` parameterize a strength-4 `CPHF(n; k, q, 4)` over a
finite field `F` of size `q` on an anisotropic elliptic-quadric ovoid such that each row `l` omits
at least one ovoid point `omitted l` (`∀ j, idx l j ≠ omitted l`). Then:
1. `C` transforms constructively into a Sherwood `SCPHF(n; k, q, 4)`.
2. For every `j` with `2 + j ≤ q` and `2 * j ≤ n * (q ^ 4 - q) + q`, there exists a covering array
   `CA(n * (q ^ 4 - q) + q - 2 * j; 4, k, q - j)`. -/
theorem proper_ovoid_cphf4_to_fused_ca (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (u w : F) (hAniso : ∀ x y : F, x ^ 2 + u * x * y + w * y ^ 2 = 0 → x = 0 ∧ y = 0)
    {n k : ℕ} (idx : Fin n → Fin k → Option (F × F))
    (omitted : Fin n → Option (F × F))
    (hOmit : ∀ (l : Fin n) (j : Fin k), idx l j ≠ omitted l)
    (hC : IsCPHF F n k 4 (fun l j => ellipticOvoidPt u w (idx l j))) :
    (∃ C' : Fin n → Fin k → Fin 4 → F, IsCPHF F n k 4 C' ∧ IsSherwood C') ∧
    ∀ j : ℕ, 2 + j ≤ Fintype.card F →
      2 * j ≤ n * (Fintype.card F ^ 4 - Fintype.card F) + Fintype.card F →
      ∃ B : Fin (n * (Fintype.card F ^ 4 - Fintype.card F) + Fintype.card F - 2 * j) →
          Fin k → Fin (Fintype.card F - j),
        IsCoveringArray
          (n * (Fintype.card F ^ 4 - Fintype.card F) + Fintype.card F - 2 * j)
          4 k (Fintype.card F - j) B := by
  let φ : Fin n → Fin 4 → F := fun l => ellipticOvoidTangent u w (omitted l)
  let r₀ : Fin n → Fin 4 := fun l => ellipticOvoidTangentNzIdx (omitted l)
  have hφ_nz : ∀ l : Fin n, φ l (r₀ l) ≠ 0 :=
    fun l => ellipticOvoidTangent_nz u w (omitted l)
  have hAvoid : ∀ (l : Fin n) (j : Fin k),
      (∑ r : Fin 4, φ l r * ellipticOvoidPt u w (idx l j) r) ≠ 0 :=
    fun l j => ellipticOvoid_tangent_ne_zero u w hAniso (hOmit l j)
  obtain ⟨C', hC', hS'⟩ := avoiding_hyperplane_to_sherwood (s := 3) hC φ r₀ hφ_nz hAvoid
  refine ⟨⟨C', hC', hS'⟩, ?_⟩
  intro j hj hN
  have hCA := sherwood_cphf_to_ca F (s := 3) C' hC' hS'
  exact ca_symbol_fusion_iter (by decide : 2 ≤ 4) j hj hN hCA

/-- **Punctured Full-Ovoid Corollary**: Any `n`-row ovoid `CPHF(n; k + 1, q, 4)` parameterized by
row-wise injective maps `idx : Fin n → (Fin (k + 1) ↪ Option (F × F))` (in particular any full-ovoid
`ACM(n, q)` with `k = q^2`) yields, upon deleting the last column, a Sherwood `SCPHF(n; k, q, 4)`
and hence `CA(n * (q^4 - q) + q; 4, k, q)`. -/
theorem punctured_ovoid_acm_to_sherwood_ca (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (u w : F) (hAniso : ∀ x y : F, x ^ 2 + u * x * y + w * y ^ 2 = 0 → x = 0 ∧ y = 0)
    {n k : ℕ} (idx : Fin n → (Fin (k + 1) ↪ Option (F × F)))
    (hC : IsCPHF F n (k + 1) 4 (fun l j => ellipticOvoidPt u w (idx l j))) :
    ∃ A : Fin (n * (Fintype.card F ^ 4 - Fintype.card F) + Fintype.card F) →
        Fin k → Fin (Fintype.card F),
      IsCoveringArray
        (n * (Fintype.card F ^ 4 - Fintype.card F) + Fintype.card F)
        4 k (Fintype.card F) A := by
  let idx' : Fin n → Fin k → Option (F × F) := fun l j => idx l j.castSucc
  let omitted : Fin n → Option (F × F) := fun l => idx l (Fin.last k)
  have hOmit : ∀ (l : Fin n) (j : Fin k), idx' l j ≠ omitted l := by
    intro l j heq
    have hj : j.castSucc = Fin.last k := (idx l).injective heq
    exact (Fin.castSucc_lt_last j).ne hj
  have hC' : IsCPHF F n k 4 (fun l j => ellipticOvoidPt u w (idx' l j)) := by
    intro cols
    let cols_lift : Fin 4 ↪ Fin (k + 1) := cols.trans Fin.castSuccEmb
    obtain ⟨l, hl⟩ := hC cols_lift
    exact ⟨l, hl⟩
  obtain ⟨⟨C', hCPHF', hSher'⟩, _⟩ := proper_ovoid_cphf4_to_fused_ca F u w hAniso idx' omitted hOmit hC'
  exact sherwood_cphf_to_ca F (s := 3) C' hCPHF' hSher'

end OvoidCphfCa
