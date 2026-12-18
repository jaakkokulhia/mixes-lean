import Mixes.SymmNamed
import Mixes.Large

/-!
# John's theorem

* `exists_maxDet`: a compact set with interior points contains an ellipsoid `e + T(B)` of
  maximal `|det T|` (existence, by compactness; the volume form is
  `SymmNamed.exists_maxEllipsoid`).
* `john_core`: if `B ⊆ K`, `K` convex, and every ellipsoid `e + T(B) ⊆ K` has `|det T| ≤ 1`,
  then `K ⊆ d B`, `d = finrank ℝ E`.
* `john_inclusion`, `exists_john`: `K ⊆ e + d T(B)` for an ellipsoid `e + T(B)` of maximal
  volume in `K`.
* `johnThm`: `Large.JohnThm E` for every finite-dimensional real inner product space `E`.

Proof of the inclusion: if `x ∈ K` with `‖x‖ = τ > d`, `u = x / τ`, the ellipsoid of
revolution with centre `p (τ - 1) u`, semi-axis `a = 1 + p (τ - 1)` along `u` and `b = √(1 - 2p)`
across lies in the convex hull of `B ∪ {x}` (the point `y` of parameter `s = ⟪u, z⟫` is
`λ x + (1 - λ) z'` with `λ = p (1 + s)` and `‖z'‖ ≤ 1`, an exact polynomial identity), and its
volume factor `a b^(d-1)` exceeds `1` for `p = (τ - d) / (4 τ d)`.
-/

open MeasureTheory Set Metric Module RealInnerProductSpace

namespace Mixes.John

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The linear map `z ↦ b z + (a - b) ⟪u, z⟫ u`: for a unit vector `u`, it multiplies by `a`
along `u` and by `b` on the orthogonal complement. -/
noncomputable def revol (u : E) (a b : ℝ) : E →ₗ[ℝ] E :=
  b • LinearMap.id + (a - b) • (innerₗ E u).smulRight u

omit [FiniteDimensional ℝ E] in
lemma revol_apply (u z : E) (a b : ℝ) :
    revol u a b z = b • z + ((a - b) * ⟪u, z⟫) • u := by
  simp [revol, mul_smul]

/-- The determinant of the map of revolution: `a b^(d-1)`. -/
lemma det_revol {u : E} (hu : ‖u‖ = 1) (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    LinearMap.det (revol u a b) = a * b ^ (finrank ℝ E - 1) := by
  have hd : 1 ≤ finrank ℝ E := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    have : Nontrivial E := ⟨⟨u, 0, this⟩⟩
    exact Module.finrank_pos
  set ob := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix ob.toBasis]
  set v : Fin (finrank ℝ E) → ℝ := fun i => ⟪ob i, u⟫
  have hM : LinearMap.toMatrix ob.toBasis ob.toBasis (revol u a b) =
      b • (1 + Matrix.replicateCol Unit (((a - b) / b) • v) * Matrix.replicateRow Unit v) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, revol_apply]
    simp only [inner_add_right, real_inner_smul_right, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply,
      smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, v, Matrix.one_apply,
      orthonormal_iff_ite.1 ob.orthonormal i j]
    rw [real_inner_comm u (ob j)]
    field_simp
  have hv : v ⬝ᵥ (((a - b) / b) • v) = (a - b) / b := by
    rw [dotProduct_smul, smul_eq_mul]
    have : v ⬝ᵥ v = 1 := by
      simp only [dotProduct, v]
      have h := ob.sum_inner_mul_inner u u
      simp only [real_inner_comm u] at h ⊢
      rw [h, real_inner_self_eq_norm_sq, hu, one_pow]
    rw [this, mul_one]
  rw [hM, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, hv,
    Fintype.card_fin]
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 1 := ⟨finrank ℝ E - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- **Containment** of the ellipsoid of revolution in the convex hull of `B ∪ {x}`. -/
lemma revol_mem {K : Set E} (hconv : Convex ℝ K) (hB : closedBall (0 : E) 1 ⊆ K) {x : E}
    (hx : x ∈ K) {τ p b : ℝ} (hτ : ‖x‖ = τ) (hτ0 : 0 < τ) (hp0 : 0 ≤ p) (hp1 : 2 * p < 1)
    (hb : b ^ 2 = 1 - 2 * p) {z : E} (hz : ‖z‖ ≤ 1) :
    revol (τ⁻¹ • x) (1 + p * (τ - 1)) b z + (p * (τ - 1)) • (τ⁻¹ • x) ∈ K := by
  set u := τ⁻¹ • x with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, hτ, norm_inv, Real.norm_of_nonneg hτ0.le, inv_mul_cancel₀ hτ0.ne']
  have hxu : x = τ • u := by rw [hudef, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul]
  set s := ⟪u, z⟫ with hsdef
  have hs : |s| ≤ 1 := (abs_real_inner_le_norm u z).trans (by rw [hu, one_mul]; exact hz)
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  set l := p * (1 + s) with hldef
  have hl0 : 0 ≤ l := mul_nonneg hp0 (by linarith)
  have hl1 : l < 1 := by nlinarith
  set β := ((1 + p * (τ - 1)) - b) * s + p * (τ - 1) - l * τ with hβ
  have hy : revol u (1 + p * (τ - 1)) b z + (p * (τ - 1)) • u - l • x = b • z + β • u := by
    rw [revol_apply, hxu, hβ, ← hsdef]
    simp only [sub_smul, add_smul, smul_smul]
    abel
  have hkey : b ^ 2 + 2 * b * β * s + β ^ 2 = (1 - l) ^ 2 := by
    rw [hβ, hldef]; linear_combination (1 - s ^ 2) * hb
  have hnorm : ‖b • z + β • u‖ ^ 2 ≤ (1 - l) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, ← hsdef, hu, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      mul_one, sq_abs]
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    nlinarith [mul_le_mul_of_nonneg_left hz2 (sq_nonneg b)]
  have hl1' : 0 < 1 - l := by linarith
  set z' := (1 - l)⁻¹ • (b • z + β • u) with hz'def
  have hz' : ‖z'‖ ≤ 1 := by
    rw [hz'def, norm_smul, norm_inv, Real.norm_of_nonneg hl1'.le, inv_mul_le_iff₀ hl1', mul_one]
    nlinarith [norm_nonneg (b • z + β • u)]
  have hyz : revol u (1 + p * (τ - 1)) b z + (p * (τ - 1)) • u = l • x + (1 - l) • z' := by
    rw [hz'def, smul_smul (1 - l), mul_inv_cancel₀ hl1'.ne', one_smul, ← hy]
    abel
  rw [hyz]
  exact hconv hx (hB (mem_closedBall_zero_iff.2 hz')) hl0 hl1'.le (by ring)

/-- **Volume gain**: for `τ > n ≥ 1` and `p = (τ - n) / (4 τ n)`, the ellipsoid of revolution
with semi-axes `a = 1 + p (τ - 1)` and `b = √(1 - 2p)` has `a b^(n-1) > 1`. -/
lemma vol_gain {n : ℕ} (hn : 1 ≤ n) {τ p : ℝ} (hτ : (n : ℝ) < τ)
    (hp : 4 * τ * n * p = τ - n) :
    1 < (1 + p * (τ - 1)) * Real.sqrt (1 - 2 * p) ^ (n - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ0 : 0 < τ := by linarith
  have h4 : 0 < 4 * τ * n := by positivity
  have hp0 : 0 < p := by
    by_contra h; rw [not_lt] at h; nlinarith [mul_nonpos_of_nonneg_of_nonpos h4.le h]
  have hpn : 4 * p * n < 1 := by nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  push_cast at hn' hτ hp hpn
  have hb2 : Real.sqrt (1 - 2 * p) ^ 2 = 1 - 2 * p := Real.sq_sqrt (by nlinarith)
  set b := Real.sqrt (1 - 2 * p)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set X := (1 + p * (τ - 1)) * b ^ m with hX
  have hX0 : 0 ≤ X := mul_nonneg (by nlinarith) (pow_nonneg hb0 m)
  have hX2 : X ^ 2 = (1 + p * (τ - 1)) ^ 2 * (1 - 2 * p) ^ m := by
    rw [hX, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hb2]
  have hbern : 1 + (m : ℝ) * (-2 * p) ≤ (1 + -2 * p) ^ m := one_add_mul_le_pow (by nlinarith) m
  have hbern' : 1 - 2 * p * m ≤ (1 - 2 * p) ^ m := by
    have e1 : (1 : ℝ) + -2 * p = 1 - 2 * p := by ring
    rw [e1] at hbern; linarith
  have h1 : 1 + 2 * p * (τ - 1) ≤ (1 + p * (τ - 1)) ^ 2 := by nlinarith [sq_nonneg (p * (τ - 1))]
  have hm : 0 ≤ 1 - 2 * p * m := by nlinarith
  have hdiff : (τ - 1) * m < 2 * τ * (m + 1) := by nlinarith
  have h2 : (1 + 2 * p * (τ - 1)) * (1 - 2 * p * m) - 1 =
      4 * p ^ 2 * (2 * τ * (m + 1) - (τ - 1) * m) := by linear_combination (-2 * p) * hp
  have h3 : 1 < (1 + 2 * p * (τ - 1)) * (1 - 2 * p * m) := by
    have : 0 < 4 * p ^ 2 * (2 * τ * (m + 1) - (τ - 1) * m) :=
      mul_pos (by positivity) (by linarith)
    linarith
  have h5 : (1 + 2 * p * (τ - 1)) * (1 - 2 * p * m) ≤ X ^ 2 := by
    rw [hX2]
    exact mul_le_mul h1 hbern' hm (sq_nonneg _)
  nlinarith

/-- **John's inclusion, normalised form.** If `K` is convex, contains the closed unit ball `B`,
and every ellipsoid `e + T(B) ⊆ K` has `|det T| ≤ 1` (so `B` is an ellipsoid of maximal volume
in `K`), then `K ⊆ d B` with `d = finrank ℝ E`. -/
theorem john_core {K : Set E} (hconv : Convex ℝ K) (hB : closedBall (0 : E) 1 ⊆ K)
    (hmax : ∀ (e : E) (T : E →ₗ[ℝ] E), (∀ z ∈ closedBall (0 : E) 1, T z + e ∈ K) →
      |LinearMap.det T| ≤ 1) :
    K ⊆ closedBall 0 (finrank ℝ E) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra hlt
  rw [not_le] at hlt
  set n := finrank ℝ E with hndef
  set τ := ‖x‖ with hτdef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [hτdef, norm_zero] at hlt; linarith
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hτ0 : 0 < τ := by linarith
  set p := (τ - n) / (4 * τ * n) with hpdef
  have h4 : 0 < 4 * τ * n := by positivity
  have hp : 4 * τ * n * p = τ - n := by rw [hpdef]; field_simp
  have hp0 : 0 < p := div_pos (by linarith) h4
  have hp1 : 2 * p < 1 := by nlinarith
  have hb2 : Real.sqrt (1 - 2 * p) ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
  have hb0 : 0 < Real.sqrt (1 - 2 * p) := Real.sqrt_pos.2 (by linarith)
  have hsub := fun z (hz : z ∈ closedBall (0 : E) 1) =>
    revol_mem hconv hB hx hτdef.symm hτ0 hp0.le hp1 hb2 (mem_closedBall_zero_iff.1 hz)
  have hdet := hmax _ _ hsub
  have hu : ‖τ⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ0.le, inv_mul_cancel₀ hτ0.ne']
  rw [det_revol hu _ hb0.ne'] at hdet
  have hg := vol_gain hn1 hlt hp
  rw [abs_of_pos (by linarith)] at hdet
  linarith

/-- The admissible pairs of a compact set form a compact set (measure-free form of
`SymmNamed.isCompact_admissible`). -/
lemma isCompact_adm {K : Set E} (hK : IsCompact K) : IsCompact (SymmNamed.admissible K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hR0 : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy => by simpa using hR hy
  have hcl : IsClosed (SymmNamed.admissible K) := by
    have : SymmNamed.admissible K = ⋂ x ∈ closedBall (0 : E) 1,
        (fun p : E × (E →L[ℝ] E) => p.2 x + p.1) ⁻¹' K := by
      ext p; simp [SymmNamed.admissible]
    rw [this]
    exact isClosed_biInter fun x _ => hK.isClosed.preimage (by fun_prop)
  refine (isCompact_closedBall (0 : E) R |>.prod (isCompact_closedBall
    (0 : E →L[ℝ] E) (R + R))).of_isClosed_subset hcl ?_
  rintro ⟨e, T⟩ hp
  have he : ‖e‖ ≤ R := hR0 _ (by simpa using hp 0 (by simp))
  have hRn : 0 ≤ R := (norm_nonneg e).trans he
  refine ⟨by simpa using he, ?_⟩
  simp only [mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun x hx => ?_
  have h1 := hR0 _ (hp x (by simp [hx]))
  calc ‖T x‖ = ‖(T x + e) - e‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖T x + e‖ + ‖e‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add h1 he

/-- **Existence of a maximal ellipsoid** (determinant form, no measure needed): a compact set
`K` with interior points contains an ellipsoid `e + T(B)`, `det T ≠ 0`, such that every
ellipsoid `e' + T'(B) ⊆ K` has `|det T'| ≤ |det T|`. -/
theorem exists_maxDet {K : Set E} (hK : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ (e : E) (T : E →ₗ[ℝ] E), LinearMap.det T ≠ 0 ∧
      (∀ z ∈ closedBall (0 : E) 1, T z + e ∈ K) ∧
      ∀ (e' : E) (T' : E →ₗ[ℝ] E), (∀ z ∈ closedBall (0 : E) 1, T' z + e' ∈ K) →
        |LinearMap.det T'| ≤ |LinearMap.det T| := by
  obtain ⟨p, hp⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  set ρ := r / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set T₀ : E →L[ℝ] E := ρ • ContinuousLinearMap.id ℝ E
  have hT₀ : (p, T₀) ∈ SymmNamed.admissible K := by
    intro x hx
    apply interior_subset
    apply hball
    simp only [mem_ball, dist_eq_norm, T₀, smul_apply,
      ContinuousLinearMap.id_apply, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hρ.le]
    have : ‖x‖ ≤ 1 := by simpa using hx
    nlinarith [norm_nonneg x]
  have hcont : Continuous fun q : E × (E →L[ℝ] E) =>
      |LinearMap.det (q.2 : E →ₗ[ℝ] E)| :=
    (ContinuousLinearMap.continuous_det.comp continuous_snd).abs
  obtain ⟨⟨e, T⟩, hmem, hmax⟩ :=
    (isCompact_adm hK).exists_isMaxOn ⟨_, hT₀⟩ hcont.continuousOn
  have hle : ∀ (e' : E) (T' : E →ₗ[ℝ] E), (∀ z ∈ closedBall (0 : E) 1, T' z + e' ∈ K) →
      |LinearMap.det T'| ≤ |LinearMap.det (T : E →ₗ[ℝ] E)| := fun e' T' h => by
    have := hmax (show (e', LinearMap.toContinuousLinearMap T') ∈ SymmNamed.admissible K from
      fun x hx => by simpa using h x hx)
    simpa using this
  refine ⟨e, T, ?_, fun z hz => hmem z hz, hle⟩
  intro h0
  have h1 := hle p (T₀ : E →ₗ[ℝ] E) (fun z hz => hT₀ z hz)
  rw [h0, abs_zero] at h1
  have h2 : LinearMap.det (T₀ : E →ₗ[ℝ] E) = ρ ^ finrank ℝ E := by
    simp [T₀, LinearMap.det_smul]
  rw [h2] at h1
  have : 0 < |ρ ^ finrank ℝ E| := abs_pos.2 (pow_ne_zero _ hρ.ne')
  linarith

/-- **John's inclusion, affine form.** If `K` is convex, `e + T(B) ⊆ K` with `det T ≠ 0`, and
every ellipsoid `e' + T'(B) ⊆ K` has `|det T'| ≤ |det T|`, then `K ⊆ e + T(d B)`,
`d = finrank ℝ E` (the inclusion is about the centre `e` of the ellipsoid). -/
theorem john_affine {K : Set E} (hconv : Convex ℝ K) {e : E} {T : E →ₗ[ℝ] E}
    (hT : LinearMap.det T ≠ 0) (hin : ∀ z ∈ closedBall (0 : E) 1, T z + e ∈ K)
    (hmax : ∀ (e' : E) (T' : E →ₗ[ℝ] E), (∀ z ∈ closedBall (0 : E) 1, T' z + e' ∈ K) →
        |LinearMap.det T'| ≤ |LinearMap.det T|) :
    K ⊆ (fun z => T z + e) '' closedBall 0 (finrank ℝ E) := by
  set Tc : E ≃ₗ[ℝ] E := T.equivOfDetNeZero hT
  have hTc : ∀ z, Tc z = T z := fun z => rfl
  set K' := (fun x => Tc.symm (x - e)) '' K with hK'
  have hconv' : Convex ℝ K' := by
    rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ a b ha hb hab
    refine ⟨a • k₁ + b • k₂, hconv hk₁ hk₂ ha hb hab, ?_⟩
    simp only [← map_smul, ← map_add]
    congr 1
    rw [smul_sub, smul_sub, show a • k₁ + b • k₂ - e = a • k₁ + b • k₂ - (a + b) • e by
      rw [hab, one_smul], add_smul]
    abel
  have hB : closedBall (0 : E) 1 ⊆ K' := fun z hz =>
    ⟨T z + e, hin z hz, by simp only [add_sub_cancel_right, ← hTc, LinearEquiv.symm_apply_apply]⟩
  have hmax' : ∀ (e' : E) (T' : E →ₗ[ℝ] E), (∀ z ∈ closedBall (0 : E) 1, T' z + e' ∈ K') →
      |LinearMap.det T'| ≤ 1 := by
    intro e' T' h
    have h2 : ∀ z ∈ closedBall (0 : E) 1, (T ∘ₗ T') z + (T e' + e) ∈ K := by
      intro z hz
      obtain ⟨k, hk, hkeq⟩ := h z hz
      have : k = Tc (T' z + e') + e := by
        rw [← hkeq, LinearEquiv.apply_symm_apply, sub_add_cancel]
      rw [this, map_add, hTc, hTc] at hk
      simpa [add_assoc] using hk
    have h3 := hmax _ _ h2
    rw [LinearMap.det_comp, abs_mul] at h3
    have hpos : 0 < |LinearMap.det T| := abs_pos.2 hT
    nlinarith
  intro x hx
  have hx' : Tc.symm (x - e) ∈ closedBall (0 : E) (finrank ℝ E) :=
    john_core hconv' hB hmax' ⟨x, hx, rfl⟩
  refine ⟨Tc.symm (x - e), hx', ?_⟩
  simp only [← hTc, LinearEquiv.apply_symm_apply, sub_add_cancel]

/-- **John's theorem** (the form `Large.JohnThm` used by Corollaries 105, 114 and 131): every
convex body `K` (compact, convex, with interior points) in a finite-dimensional real inner
product space has an affine image `L K + t` with `B ⊆ L K + t ⊆ d B`, `d = finrank ℝ E`. -/
theorem johnThm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] : Large.JohnThm E := by
  intro K hK hconv hint
  obtain ⟨e, T, hT, hTK, hmax⟩ := exists_maxDet hK hint
  have hJ := john_affine hconv hT hTK hmax
  set Tc : E ≃L[ℝ] E := (T.equivOfDetNeZero hT).toContinuousLinearEquiv
  have hTc : ∀ z, Tc z = T z := fun z => rfl
  have hval : ∀ z, Large.affE Tc.symm (-(Tc.symm e)) (T z + e) = z := fun z => by
    change Tc.symm (T z + e) + -(Tc.symm e) = z
    rw [map_add, ← hTc, ContinuousLinearEquiv.symm_apply_apply,
      add_neg_cancel_right]
  refine ⟨Tc.symm, -(Tc.symm e), fun z hz => ⟨T z + e, hTK z hz, hval z⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hJ hk
  rw [hval]
  exact hz

section Volume

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **John's inclusion** (volume form): if `e + T(B)` is an ellipsoid of maximal volume in the
convex set `K` (`SymmNamed.IsMaxEllipsoid`) and `det T ≠ 0`, then `K ⊆ e + T(d B)`,
`d = finrank ℝ E`. -/
theorem john_inclusion {K : Set E} (hconv : Convex ℝ K) {e : E} {T : E →ₗ[ℝ] E}
    (hT : LinearMap.det T ≠ 0) (hmax : SymmNamed.IsMaxEllipsoid K e T) :
    K ⊆ (fun z => T z + e) '' closedBall 0 (finrank ℝ E) := by
  refine john_affine hconv hT (fun z hz => hmax.1 ⟨z, hz, rfl⟩) fun e' T' h => ?_
  have h1 := hmax.2 e' T' (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)
  rw [SymmCor.volume_ell, SymmCor.volume_ell] at h1
  have hB0 : volume (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos volume 0 one_pos).ne'
  have hBt : volume (closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left hB0 hBt).1 h1
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h2

/-- **John's theorem** (ellipsoid form, tasks 1 and 2): a convex body `K` contains an ellipsoid
`e + T(B)` of maximal volume (`SymmNamed.exists_maxEllipsoid`), and `K ⊆ e + T(d B)`. -/
theorem exists_john {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) :
    ∃ (e : E) (T : E →ₗ[ℝ] E), LinearMap.det T ≠ 0 ∧ SymmNamed.IsMaxEllipsoid K e T ∧
      K ⊆ (fun z => T z + e) '' closedBall 0 (finrank ℝ E) := by
  obtain ⟨e, T, hT, hmax⟩ := SymmNamed.exists_maxEllipsoid hK hint
  exact ⟨e, T, hT, hmax, john_inclusion hconv hT hmax⟩

end Volume

end Mixes.John
