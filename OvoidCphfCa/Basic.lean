module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Covering Arrays, Covering Perfect Hash Families, Sherwood Expansion, and Symbol Fusion

This module defines strength-`t` covering arrays `IsCoveringArrayLambda`, covering perfect hash
families `IsCPHFLambda`, and Sherwood normal forms `IsSherwood`, and proves from first principles:
1. The CPHF-to-CA expansion theorem `cphf_to_ca` producing a `CA(n*(q^t - 1) + 1; t, k, q)`.
2. The Sherwood CPHF-to-CA expansion theorem `sherwood_cphf_to_ca` producing a
   `CA(n*(q^t - q) + q; t, k, q)`.
3. The Colbourn--Keri--Rivas Soriano--Schlage-Puchta symbol fusion theorem `ca_symbol_fusion`
   (`CA(N + 2; t, k, v + 1) → CA(N; t, k, v)` for `t ≥ 2` and `v ≥ 2`, and iterated `N - 2*j`).
-/

@[expose] public section

namespace OvoidCphfCa

open scoped BigOperators Matrix

/-- A `λ`-covering array `CA_λ(N; t, k, v)` is an `N × k` array over `Fin v` such that for every
injective `t`-tuple of columns `cols : Fin t ↪ Fin k` and every target `x : Fin t → Fin v`,
at least `λ` rows match `x` on `cols`. -/
def IsCoveringArrayLambda (lam N t k v : ℕ) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ (cols : Fin t ↪ Fin k) (x : Fin t → Fin v),
    lam ≤ (Finset.univ.filter (fun r : Fin N => ∀ i : Fin t, A r (cols i) = x i)).card

/-- An index-1 covering array `CA(N; t, k, v)`: every `t`-tuple appears in at least one row. -/
def IsCoveringArray (N t k v : ℕ) (A : Fin N → Fin k → Fin v) : Prop :=
  ∀ (cols : Fin t ↪ Fin k) (x : Fin t → Fin v),
    ∃ r : Fin N, ∀ i : Fin t, A r (cols i) = x i

lemma isCoveringArray_iff_lambda_one (N t k v : ℕ) (A : Fin N → Fin k → Fin v) :
    IsCoveringArray N t k v A ↔ IsCoveringArrayLambda 1 N t k v A := by
  unfold IsCoveringArray IsCoveringArrayLambda
  constructor
  · intro h cols x
    obtain ⟨r, hr⟩ := h cols x
    exact Finset.one_le_card.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  · intro h cols x
    obtain ⟨r, hr⟩ := Finset.one_le_card.mp (h cols x)
    exact ⟨r, (Finset.mem_filter.mp hr).2⟩

/-- Deleting columns (`k' ≤ k`) preserves `IsCoveringArray`. -/
theorem IsCoveringArray.mono_cols {N t k k' v : ℕ} (hk : k' ≤ k)
    {A : Fin N → Fin k → Fin v} (hA : IsCoveringArray N t k v A) :
    IsCoveringArray N t k' v (fun r j => A r (Fin.castLE hk j)) := by
  intro cols x
  let cols' : Fin t ↪ Fin k := cols.trans (Fin.castLEEmb hk)
  obtain ⟨r, hr⟩ := hA cols' x
  exact ⟨r, fun i => hr i⟩

/-- The `t × t` submatrix of row `l` of a vector array `C` restricted to `cols : Fin t → Fin k`. -/
def cphfSubmatrix {F : Type*} {n k t : ℕ}
    (C : Fin n → Fin k → Fin t → F) (l : Fin n) (cols : Fin t → Fin k) :
    Matrix (Fin t) (Fin t) F :=
  Matrix.of fun i m => C l (cols i) m

/-- A covering perfect hash family `CPHF(n; k, q, t)` over a field `F`: for every `t`-subset of
columns `cols : Fin t ↪ Fin k`, there exists a row `l` whose `t × t` submatrix is nonsingular. -/
def IsCPHF (F : Type*) [CommRing F] (n k t : ℕ) (C : Fin n → Fin k → Fin t → F) : Prop :=
  ∀ cols : Fin t ↪ Fin k, ∃ l : Fin n, (cphfSubmatrix C l cols).det ≠ 0

/-- A `λ`-covering perfect hash family `CPHF_λ(n; k, q, t)` over `F`. -/
def IsCPHFLambda (F : Type*) [CommRing F] [DecidableEq F]
    (lam n k t : ℕ) (C : Fin n → Fin k → Fin t → F) : Prop :=
  ∀ cols : Fin t ↪ Fin k,
    lam ≤ (Finset.univ.filter (fun l : Fin n => (cphfSubmatrix C l cols).det ≠ 0)).card

/-- A vector array is in Sherwood normal form when coordinate `0` of every entry equals `1`. -/
def IsSherwood {F : Type*} [One F] {n k s : ℕ}
    (C : Fin n → Fin k → Fin (s + 1) → F) : Prop :=
  ∀ (l : Fin n) (j : Fin k), C l j 0 = 1

/-- Key linear-algebraic lemma: if `(cphfSubmatrix C l cols).det ≠ 0` over a field `F`, then every
target `y : Fin t → F` is realized by a unique linear combination `u : Fin t → F`. -/
lemma exists_vec_mulVec_eq {F : Type*} [Field F] {n k t : ℕ}
    (C : Fin n → Fin k → Fin t → F) (l : Fin n) (cols : Fin t → Fin k)
    (hdet : (cphfSubmatrix C l cols).det ≠ 0) (y : Fin t → F) :
    ∃ u : Fin t → F, (∀ i : Fin t, ∑ m : Fin t, C l (cols i) m * u m = y i) ∧
      ((∃ i : Fin t, y i ≠ 0) → u ≠ 0) := by
  let M := cphfSubmatrix C l cols
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let u : Fin t → F := M⁻¹.mulVec y
  have hMu : M.mulVec u = y := by
    change M.mulVec (M⁻¹.mulVec y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  refine ⟨u, ?_, ?_⟩
  · intro i
    have hi := congr_fun hMu i
    simpa [Matrix.mulVec, dotProduct, M, cphfSubmatrix] using hi
  · rintro ⟨i, hyi⟩ hu0
    have hi := congr_fun hMu i
    rw [hu0, Matrix.mulVec_zero] at hi
    exact hyi hi.symm

/-- In Sherwood form (`C l j 0 = 1`), any non-constant target `y : Fin (s + 1) → F` requires a
coefficient vector `u` with a nonzero entry at some index `m.succ` (`m : Fin s`). -/
lemma sherwood_nonconst_vec_has_nonzero_tail {F : Type*} [CommRing F] {n k s : ℕ}
    {C : Fin n → Fin k → Fin (s + 1) → F} (hS : IsSherwood C)
    {l : Fin n} {cols : Fin (s + 1) → Fin k} {u y : Fin (s + 1) → F}
    (hu : ∀ i : Fin (s + 1), ∑ m : Fin (s + 1), C l (cols i) m * u m = y i)
    {i₁ i₂ : Fin (s + 1)} (hne : y i₁ ≠ y i₂) :
    ∃ m : Fin s, u m.succ ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hconst : ∀ i : Fin (s + 1), y i = u 0 := by
    intro i
    rw [← hu i, Fin.sum_univ_succ, hS l (cols i), one_mul]
    have hsum0 : (∑ x : Fin s, C l (cols i) x.succ * u x.succ) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzero x, mul_zero]
    rw [hsum0, add_zero]
  exact hne ((hconst i₁).trans (hconst i₂).symm)

/-- **CPHF-to-CA Expansion Theorem**: A `CPHF(n; k, q, t)` over a finite field `F` of size `q`
with `t ≥ 1` yields a `CA(n * (q^t - 1) + 1; t, k, q)`. -/
theorem cphf_to_ca (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k s : ℕ} (C : Fin n → Fin k → Fin (s + 1) → F)
    (hC : IsCPHF F n k (s + 1) C) :
    ∃ A : Fin (n * (Fintype.card F ^ (s + 1) - 1) + 1) → Fin k → Fin (Fintype.card F),
      IsCoveringArray (n * (Fintype.card F ^ (s + 1) - 1) + 1) (s + 1) k (Fintype.card F) A := by
  let q := Fintype.card F
  let eqF : F ≃ Fin q := Fintype.equivFin F
  let NonZeroVec := { u : Fin (s + 1) → F // u ≠ 0 }
  have hcard_nz : Fintype.card NonZeroVec = q ^ (s + 1) - 1 := by
    have hcompl := Fintype.card_subtype_compl (fun u : Fin (s + 1) → F => u = 0)
    rw [Fintype.card_subtype_eq] at hcompl
    simp [NonZeroVec, q]
  let RowIdx := Option (Fin n × NonZeroVec)
  have hcard_row : Fintype.card RowIdx = n * (q ^ (s + 1) - 1) + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, hcard_nz]
  let eqRow : Fin (n * (q ^ (s + 1) - 1) + 1) ≃ RowIdx :=
    (finCongr hcard_row.symm).trans (Fintype.equivFin RowIdx).symm
  let A : Fin (n * (q ^ (s + 1) - 1) + 1) → Fin k → Fin q := fun r j =>
    match eqRow r with
    | none => eqF 0
    | some (l, u) => eqF (∑ m : Fin (s + 1), C l j m * u.1 m)
  refine ⟨A, ?_⟩
  intro cols x
  let y : Fin (s + 1) → F := fun i => eqF.symm (x i)
  by_cases hy0 : ∀ i : Fin (s + 1), y i = 0
  · refine ⟨eqRow.symm none, fun i => ?_⟩
    simp only [A, Equiv.apply_symm_apply]
    have hxi : x i = eqF 0 := by
      have := congr_arg eqF (hy0 i)
      simpa [y] using this
    exact hxi.symm
  · push Not at hy0
    obtain ⟨l, hdet⟩ := hC cols
    obtain ⟨u, hu, hunz⟩ := exists_vec_mulVec_eq C l cols hdet y
    have u_ne : u ≠ 0 := hunz hy0
    refine ⟨eqRow.symm (some (l, ⟨u, u_ne⟩)), fun i => ?_⟩
    simp only [A, Equiv.apply_symm_apply]
    rw [hu i]
    simp [y]

/-- **Sherwood CPHF-to-CA Expansion Theorem**: A Sherwood `SCPHF(n; k, q, s + 1)` over a finite
field `F` of size `q` yields a `CA(n * (q^(s + 1) - q) + q; s + 1, k, q)`. -/
theorem sherwood_cphf_to_ca (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k s : ℕ} (C : Fin n → Fin k → Fin (s + 1) → F)
    (hC : IsCPHF F n k (s + 1) C) (hS : IsSherwood C) :
    ∃ A : Fin (n * (Fintype.card F ^ (s + 1) - Fintype.card F) + Fintype.card F) →
        Fin k → Fin (Fintype.card F),
      IsCoveringArray
        (n * (Fintype.card F ^ (s + 1) - Fintype.card F) + Fintype.card F)
        (s + 1) k (Fintype.card F) A := by
  let q := Fintype.card F
  let eqF : F ≃ Fin q := Fintype.equivFin F
  let AxisPred : (Fin (s + 1) → F) → Prop := fun u => ∀ m : Fin s, u m.succ = 0
  let NonAxisVec := { u : Fin (s + 1) → F // ¬ AxisPred u }
  let axisEquiv : F ≃ { u : Fin (s + 1) → F // AxisPred u } :=
    { toFun := fun a => ⟨Fin.cons a (fun _ => 0), fun m => by simp⟩
      invFun := fun u => u.1 0
      left_inv := fun a => by simp
      right_inv := fun u => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro m
          simp [u.2 m] }
  have hcard_axis : Fintype.card { u : Fin (s + 1) → F // AxisPred u } = q :=
    Fintype.card_congr axisEquiv.symm
  have hcard_nonaxis : Fintype.card NonAxisVec = q ^ (s + 1) - q := by
    have hcompl := Fintype.card_subtype_compl AxisPred
    simp [NonAxisVec, hcard_axis, q] at hcompl ⊢
  let RowIdx := (Fin n × NonAxisVec) ⊕ F
  have hcard_row : Fintype.card RowIdx = n * (q ^ (s + 1) - q) + q := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard_nonaxis]
  let eqRow : Fin (n * (q ^ (s + 1) - q) + q) ≃ RowIdx :=
    (finCongr hcard_row.symm).trans (Fintype.equivFin RowIdx).symm
  let A : Fin (n * (q ^ (s + 1) - q) + q) → Fin k → Fin q := fun r j =>
    match eqRow r with
    | Sum.inl (l, u) => eqF (∑ m : Fin (s + 1), C l j m * u.1 m)
    | Sum.inr a => eqF a
  refine ⟨A, ?_⟩
  intro cols x
  let y : Fin (s + 1) → F := fun i => eqF.symm (x i)
  by_cases hconst : ∀ i : Fin (s + 1), y i = y 0
  · refine ⟨eqRow.symm (Sum.inr (y 0)), fun i => ?_⟩
    simp only [A, Equiv.apply_symm_apply]
    rw [← hconst i]
    simp [y]
  · push Not at hconst
    obtain ⟨i₁, hi₁⟩ := hconst
    obtain ⟨l, hdet⟩ := hC cols
    obtain ⟨u, hu, _⟩ := exists_vec_mulVec_eq C l cols hdet y
    have hna : ¬ AxisPred u := by
      intro hax
      obtain ⟨m, hm⟩ := sherwood_nonconst_vec_has_nonzero_tail hS hu hi₁
      exact hm (hax m)
    refine ⟨eqRow.symm (Sum.inl (l, ⟨u, hna⟩)), fun i => ?_⟩
    simp only [A, Equiv.apply_symm_apply, hu i, y, Equiv.apply_symm_apply]

/-- **Symbol Fusion Theorem (Colbourn--Keri--Rivas Soriano--Schlage-Puchta)**:
For `t ≥ 2` and `v ≥ 2`, any `CA(N + 2; t, k, v + 1)` yields a `CA(N; t, k, v)`. -/
theorem ca_symbol_fusion {N t k v : ℕ} (ht : 2 ≤ t) (hv : 2 ≤ v)
    (A : Fin (N + 2) → Fin k → Fin (v + 1))
    (hA : IsCoveringArray (N + 2) t k (v + 1) A) :
    ∃ B : Fin N → Fin k → Fin v, IsCoveringArray N t k v B := by
  have hv_pos : 0 < v := by omega
  let zero_v : Fin v := ⟨0, hv_pos⟩
  let top : Fin (v + 1) := Fin.last v
  -- Columnwise symbol permutation sending `A 0 c` to `top = v`
  let permCol : Fin k → Equiv.Perm (Fin (v + 1)) := fun c => Equiv.swap (A 0 c) top
  let A' : Fin (N + 2) → Fin k → Fin (v + 1) := fun r c => permCol c (A r c)
  have hA'0 : ∀ c : Fin k, A' 0 c = top := by
    intro c
    simp [A', permCol]
  have hA'_cov : IsCoveringArray (N + 2) t k (v + 1) A' := by
    intro cols y
    obtain ⟨r, hr⟩ := hA cols (fun i => (permCol (cols i)).symm (y i))
    refine ⟨r, fun i => ?_⟩
    simp [A', hr i]
  -- Fallback symbol in `Fin v` for each column from row `1`
  let fallback : Fin k → Fin v := fun c =>
    if h : A' 1 c = top then zero_v
    else ⟨(A' 1 c).val, Nat.lt_of_le_of_ne (Fin.is_le (A' 1 c)) (by
      intro hval
      exact h (Fin.ext hval))⟩
  let projectSym : Fin k → Fin (v + 1) → Fin v := fun c s =>
    if hs : s = top then fallback c
    else ⟨s.val, Nat.lt_of_le_of_ne (Fin.is_le s) (by
      intro hval
      exact hs (Fin.ext hval))⟩
  -- Keep rows `r.succ.succ` (`r : Fin N`), deleting rows `0` and `1`
  let B : Fin N → Fin k → Fin v := fun r c => projectSym c (A' r.succ.succ c)
  refine ⟨B, ?_⟩
  intro cols x
  let liftSym : Fin v → Fin (v + 1) := Fin.castSucc
  have hlift_ne_top : ∀ z : Fin v, liftSym z ≠ top := by
    intro z hz
    have : z.val = v := congr_arg Fin.val hz
    omega
  have hproj_lift : ∀ (c : Fin k) (z : Fin v), projectSym c (liftSym z) = z := by
    intro c z
    have hne := hlift_ne_top z
    simp [projectSym, hne, liftSym]
  -- Case split on whether row `1` in `A'` already equals `liftSym ∘ x` on `cols`
  by_cases hrow1 : ∀ i : Fin t, A' 1 (cols i) = liftSym (x i)
  · -- Construct modified target `y` with `y i₀ = top` and `y i = liftSym (x i)` for `i ≠ i₀`
    let i₀ : Fin t := ⟨0, by omega⟩
    let i₁ : Fin t := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by
      intro h
      have := congr_arg Fin.val h
      simp [i₀, i₁] at this
    let y : Fin t → Fin (v + 1) := fun i => if i = i₀ then top else liftSym (x i)
    obtain ⟨r, hr⟩ := hA'_cov cols y
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      subst hr0
      have h1 := hr i₁
      rw [hA'0 (cols i₁)] at h1
      simp only [y, hi₀₁.symm, ↓reduceIte] at h1
      exact hlift_ne_top (x i₁) h1.symm
    have hr_ne1 : r ≠ 1 := by
      intro hr1
      subst hr1
      have h0 := hr i₀
      rw [hrow1 i₀] at h0
      simp only [y, ↓reduceIte] at h0
      exact hlift_ne_top (x i₀) h0
    -- Write `r = r'.succ.succ` since `r ≠ 0` and `r ≠ 1`
    obtain ⟨r1, rfl⟩ := Fin.exists_succ_eq.mpr hr_ne0
    have hr1_ne0 : r1 ≠ 0 := by
      intro h0
      subst h0
      exact hr_ne1 rfl
    obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr1_ne0
    refine ⟨r', fun i => ?_⟩
    simp only [B]
    rw [hr i]
    by_cases hi : i = i₀
    · subst hi
      simp only [y, ↓reduceIte, projectSym]
      have h1top : A' 1 (cols i₀) ≠ top := by
        rw [hrow1 i₀]
        exact hlift_ne_top (x i₀)
      simp only [fallback, h1top, ↓reduceDIte]
      ext
      have := congr_arg Fin.val (hrow1 i₀)
      simpa [liftSym] using this
    · simp only [y, hi, ↓reduceIte]
      exact hproj_lift (cols i) (x i)
  · -- Direct realization of `liftSym ∘ x` avoids both row `0` and row `1`!
    obtain ⟨r, hr⟩ := hA'_cov cols (fun i => liftSym (x i))
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      subst hr0
      let i₀ : Fin t := ⟨0, by omega⟩
      have h0 := hr i₀
      rw [hA'0 (cols i₀)] at h0
      exact hlift_ne_top (x i₀) h0.symm
    have hr_ne1 : r ≠ 1 := by
      intro hr1
      subst hr1
      exact hrow1 hr
    obtain ⟨r1, rfl⟩ := Fin.exists_succ_eq.mpr hr_ne0
    have hr1_ne0 : r1 ≠ 0 := by
      intro h0
      subst h0
      exact hr_ne1 rfl
    obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr1_ne0
    refine ⟨r', fun i => ?_⟩
    simp only [B]
    rw [hr i]
    exact hproj_lift (cols i) (x i)

/-- Iterated symbol fusion: fusing `j` symbols (`0 ≤ j` with `2 + j ≤ v`) removes `2 * j` rows. -/
theorem ca_symbol_fusion_iter {N t k v : ℕ} (ht : 2 ≤ t) :
    ∀ j : ℕ, 2 + j ≤ v → 2 * j ≤ N →
      (∃ A : Fin N → Fin k → Fin v, IsCoveringArray N t k v A) →
      ∃ B : Fin (N - 2 * j) → Fin k → Fin (v - j), IsCoveringArray (N - 2 * j) t k (v - j) B
  | 0, _, _, ⟨A, hA⟩ => ⟨A, hA⟩
  | j + 1, hv, hN, hA => by
      have hv_j : 2 + j ≤ v := by omega
      have hN_j : 2 * j ≤ N := by omega
      obtain ⟨B₀, hB₀⟩ := ca_symbol_fusion_iter ht j hv_j hN_j hA
      have hN_eq : N - 2 * j = (N - 2 * (j + 1)) + 2 := by omega
      have hv_eq : v - j = (v - (j + 1)) + 1 := by omega
      have hv_ge2 : 2 ≤ v - (j + 1) := by omega
      let B₀' : Fin ((N - 2 * (j + 1)) + 2) → Fin k → Fin ((v - (j + 1)) + 1) :=
        fun r c => Fin.cast hv_eq (B₀ (Fin.cast hN_eq.symm r) c)
      have hB₀' : IsCoveringArray ((N - 2 * (j + 1)) + 2) t k ((v - (j + 1)) + 1) B₀' := by
        intro cols x
        obtain ⟨r, hr⟩ := hB₀ cols (fun i => Fin.cast hv_eq.symm (x i))
        refine ⟨Fin.cast hN_eq r, fun i => ?_⟩
        simp [B₀', hr i]
      exact ca_symbol_fusion ht hv_ge2 B₀' hB₀'

end OvoidCphfCa
