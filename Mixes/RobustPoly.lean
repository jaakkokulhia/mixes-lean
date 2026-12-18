import Mixes.RobustUncond
import Mixes.PolyB

/-!
# Corollary 93 (b), second sentence: named members of the open set

Corollary 93 (b) gives `ε > 0` such that `U(K)` is `n`-completely mixable for every `n ≥ 3` and
every planar convex body `K` with `δ(K, B) < 1 + ε` (`RobustUncond.cor93b_uncond`). Its second
sentence names members of this set:

* `poly_eventually`: the regular `k`-gons for `k` large enough (`k₀` is not explicit);
* `ellipse_cm`: every ellipse (the image of the unit disc under an affine bijection);
* `exists_asymmetric_near_disc`, `asymmetric_cm`: bodies without any nontrivial affine symmetry,
  arbitrarily close to the disc. The body is `capBody c`, the unit disc with three caps cut off
  by chords at distance `c` from `0`, with unit normals `1`, `i`, `(-3 + 4i)/5`.
-/

open MeasureTheory Set Metric Real

namespace Mixes.RobustPoly

/-- The closed ball of radius `t > 0` is the image of the unit ball under the homothety of
ratio `t` about `0`. -/
lemma closedBall_subset_homothety {t : ℝ} (ht : 0 < t) :
    closedBall (0 : ℂ) t ⊆ AffineMap.homothety (0 : ℂ) t '' closedBall 0 1 := by
  intro z hz
  refine ⟨t⁻¹ • z, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_le_iff₀ ht]
    linarith
  · simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul,
      mul_inv_cancel₀ ht.ne', one_smul]

/-! ## Regular polygons -/

lemma secR_ge_one {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Poly.secR k := by
  have h0 := PolyB.cos_pi_div_pos hk
  rw [Poly.secR, le_div_iff₀ h0, one_mul]
  exact cos_le_one _

lemma tendsto_secR : Filter.Tendsto (fun k : ℕ => Poly.secR k) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun k : ℕ => π / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat π
  have h2 : Filter.Tendsto (fun k : ℕ => cos (π / k)) Filter.atTop (nhds 1) := by
    have := (continuous_cos.tendsto 0).comp h1
    rw [cos_zero] at this
    exact this
  have h3 := h2.inv₀ one_ne_zero
  simpa [Poly.secR, one_div] using h3

/-- `δ(P_k, B) ≤ sec(π/k)`: the regular `k`-gon with inradius `1` lies between the unit disc and
the disc of radius `sec(π/k)`. -/
lemma poly_bmclose {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (h : Poly.secR k < 1 + ε) :
    Robust.BMClose (PolyB.poly k) (closedBall 0 1) ε := by
  refine ⟨AffineEquiv.refl ℝ ℂ, 0, Poly.secR k, secR_ge_one hk, h, ?_, ?_⟩
  · simpa [PolyB.disc] using PolyB.disc_subset_poly k
  · simp only [AffineEquiv.coe_refl, image_id]
    exact (PolyB.poly_subset_closedBall hk).trans
      (closedBall_subset_homothety (by linarith [secR_ge_one hk]))

/-- **Corollary 93 (b)**, regular polygons: there is `k₀` such that the uniform distribution on
the regular `k`-gon is `n`-completely mixable for every `k ≥ k₀` and every `n ≥ 3`. (The value
of `k₀` is not explicit: it comes from the `ε` of Corollary 93 (b) and `sec(π/k) → 1`.) -/
theorem poly_eventually : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ n, 3 ≤ n →
    CompletelyMixable n (unifSet (PolyB.poly k)) := by
  obtain ⟨ε, hε, hcm⟩ := RobustUncond.cor93b_uncond
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1
    (tendsto_secR.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
  refine ⟨max k₁ 3, fun k hk n hn => ?_⟩
  have hk3 : 3 ≤ k := le_of_max_le_right hk
  exact hcm _ (PolyB.convex_poly k) (PolyB.isCompact_poly hk3)
    (poly_bmclose hk3 (hk₁ k (le_of_max_le_left hk))) n hn

/-! ## Ellipses -/

/-- **Corollary 93 (b)**, ellipses: the uniform distribution on every ellipse, the image of the
closed unit disc under an affine bijection `T` of the plane, is `n`-completely mixable for every
`n ≥ 3` (here `δ(K, B) = 1`, the case `t = 1`). -/
theorem ellipse_cm (T : ℂ ≃ᵃ[ℝ] ℂ) (n : ℕ) (hn : 3 ≤ n) :
    CompletelyMixable n (unifSet (T '' closedBall (0 : ℂ) 1)) := by
  obtain ⟨ε, hε, hcm⟩ := RobustUncond.cor93b_uncond
  have hconv : Convex ℝ (T '' closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).affine_image T.toAffineMap
  have hcpt : IsCompact (T '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image T.toAffineMap.continuous_of_finiteDimensional
  refine hcm _ hconv hcpt ⟨T.symm, 0, 1, le_rfl, by linarith, ?_, ?_⟩ n hn
  · rw [← image_comp]; simp
  · rw [← image_comp]; simp

/-! ## A body without nontrivial affine symmetry -/

/-- The third cap normal `w = (-3 + 4i)/5`. -/
noncomputable def wdir : ℂ := ⟨-3 / 5, 4 / 5⟩

/-- `capBody c`: the closed unit disc with the three caps `Re z > c`, `Im z > c` and
`Re (z · conj w) > c` cut off, `w = (-3 + 4i)/5`. -/
def capBody (c : ℝ) : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 ≤ 1 ∧ z.re ≤ c ∧ z.im ≤ c ∧ -(3 / 5) * z.re + 4 / 5 * z.im ≤ c}

lemma sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma norm_le_one_iff (z : ℂ) : ‖z‖ ≤ 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [← sq_norm_eq, sq_le_one_iff₀ (norm_nonneg z)]

lemma capBody_subset_closedBall (c : ℝ) : capBody c ⊆ closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall, dist_zero_right, norm_le_one_iff]
  exact hz.1

lemma smul_mem_capBody {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {z : ℂ}
    (hz : z.re ^ 2 + z.im ^ 2 ≤ 1) : c • z ∈ capBody c := by
  simp only [capBody, mem_ofPred_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have hx : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
  have hy : z.im ≤ 1 := by nlinarith [sq_nonneg z.re, sq_nonneg (z.im - 1)]
  have hw : -(3 / 5) * z.re + 4 / 5 * z.im ≤ 1 := by
    nlinarith [sq_nonneg (4 / 5 * z.re + 3 / 5 * z.im),
      sq_nonneg (-(3 / 5) * z.re + 4 / 5 * z.im - 1)]
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, by nlinarith, by nlinarith, by nlinarith⟩
  have : (c * z.re) ^ 2 + (c * z.im) ^ 2 = c ^ 2 * (z.re ^ 2 + z.im ^ 2) := by ring
  rw [this]
  nlinarith [sq_nonneg c]

lemma convex_capBody (c : ℝ) : Convex ℝ (capBody c) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  simp only [capBody, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  refine ⟨?_, by nlinarith, by nlinarith, by nlinarith⟩
  have e : (a * x.re + b * y.re) ^ 2 + (a * x.im + b * y.im) ^ 2 =
      a * (x.re ^ 2 + x.im ^ 2) + b * (y.re ^ 2 + y.im ^ 2)
        - a * b * ((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  rw [e]
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg (x.re - y.re)) (sq_nonneg (x.im - y.im))),
    mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]

lemma isClosed_capBody (c : ℝ) : IsClosed (capBody c) := by
  have cre := Complex.continuous_re
  have cim := Complex.continuous_im
  have h1 : IsClosed {z : ℂ | z.re ^ 2 + z.im ^ 2 ≤ 1} :=
    isClosed_le ((cre.pow 2).add (cim.pow 2)) continuous_const
  have h2 : IsClosed {z : ℂ | z.re ≤ c} := isClosed_le cre continuous_const
  have h3 : IsClosed {z : ℂ | z.im ≤ c} := isClosed_le cim continuous_const
  have h4 : IsClosed {z : ℂ | -(3 / 5) * z.re + 4 / 5 * z.im ≤ c} :=
    isClosed_le ((continuous_const.mul cre).add (continuous_const.mul cim)) continuous_const
  have : capBody c = {z : ℂ | z.re ^ 2 + z.im ^ 2 ≤ 1} ∩ ({z : ℂ | z.re ≤ c} ∩
      ({z : ℂ | z.im ≤ c} ∩ {z : ℂ | -(3 / 5) * z.re + 4 / 5 * z.im ≤ c})) := rfl
  rw [this]
  exact h1.inter (h2.inter (h3.inter h4))

lemma isCompact_capBody (c : ℝ) : IsCompact (capBody c) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_capBody c)
    (isBounded_closedBall.subset (capBody_subset_closedBall c))

lemma interior_capBody_nonempty {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (interior (capBody c)).Nonempty := by
  have hsub : ball (0 : ℂ) c ⊆ capBody c := by
    intro z hz
    have hz' : ‖z‖ < c := by simpa using hz
    have e : z = c • (c⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
    rw [e]
    refine smul_mem_capBody hc0 hc1 ((norm_le_one_iff _).1 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc0, inv_mul_le_iff₀ hc0]
    linarith
  exact ⟨0, interior_maximal hsub isOpen_ball (mem_ball_self hc0)⟩

/-- `δ(capBody c, B) ≤ 1/c`: `c B ⊆ capBody c ⊆ B`. -/
lemma capBody_bmclose {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (h : c⁻¹ < 1 + ε) :
    Robust.BMClose (capBody c) (closedBall 0 1) ε := by
  have hu : (c⁻¹ : ℝ) ≠ 0 := inv_ne_zero hc0.ne'
  refine ⟨AffineEquiv.homothetyUnitsMulHom (0 : ℂ) (Units.mk0 c⁻¹ hu), 0, c⁻¹,
    (one_le_inv₀ hc0).2 hc1, h, ?_, ?_⟩
  · intro z hz
    refine ⟨c • z, smul_mem_capBody hc0 hc1 ((norm_le_one_iff z).1 (by simpa using hz)), ?_⟩
    simp only [AffineEquiv.coe_homothetyUnitsMulHom_apply, Units.val_mk0,
      AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul,
      inv_mul_cancel₀ hc0.ne', one_smul]
  · simp only [AffineEquiv.coe_homothetyUnitsMulHom_apply, Units.val_mk0]
    exact image_mono (capBody_subset_closedBall c)

/-- Moving a point of `capBody c` off the circle along a unit vector `v` by at most `δ` stays in
`capBody c` when `δ` is below every slack. -/
lemma move_mem {c : ℝ} {z v : ℂ} (hz : z ∈ capBody c) (hv : v.re ^ 2 + v.im ^ 2 = 1) {δ : ℝ}
    (hδ1 : 3 * δ ≤ 1 - (z.re ^ 2 + z.im ^ 2))
    (h1 : δ * |v.re| ≤ c - z.re) (h2 : δ * |v.im| ≤ c - z.im)
    (h3 : δ * |-(3 / 5) * v.re + 4 / 5 * v.im| ≤ c - (-(3 / 5) * z.re + 4 / 5 * z.im))
    {t : ℝ} (ht : |t| ≤ δ) : z + t • v ∈ capBody c := by
  obtain ⟨hz1, -, -, -⟩ := hz
  simp only [capBody, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  have hδ0 : 0 ≤ δ := (abs_nonneg t).trans ht
  have hδ3 : δ ≤ 1 / 3 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hsq : (z.re * v.re + z.im * v.im) ^ 2 ≤ 1 := by
    have e : (z.re * v.re + z.im * v.im) ^ 2 + (z.re * v.im - z.im * v.re) ^ 2 =
        (z.re ^ 2 + z.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by ring
    rw [hv, mul_one] at e
    nlinarith [sq_nonneg (z.re * v.im - z.im * v.re)]
  have hzv : |z.re * v.re + z.im * v.im| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have e1 : t * (z.re * v.re + z.im * v.im) ≤ δ := by
    calc _ ≤ |t * (z.re * v.re + z.im * v.im)| := le_abs_self _
      _ = |t| * |z.re * v.re + z.im * v.im| := abs_mul _ _
      _ ≤ δ * 1 := mul_le_mul ht hzv (abs_nonneg _) hδ0
      _ = δ := mul_one δ
  have e2 : t ^ 2 ≤ δ := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  have bnd : ∀ s : ℝ, t * s ≤ δ * |s| := fun s =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  have r1 := bnd v.re
  have r2 := bnd v.im
  have r3 := bnd (-(3 / 5) * v.re + 4 / 5 * v.im)
  have e3 : t ^ 2 * (v.re ^ 2 + v.im ^ 2) = t ^ 2 := by rw [hv, mul_one]
  refine ⟨by nlinarith, by linarith, by linarith, by linarith⟩

/-- A point of `capBody c` inside the open unit disc is not an extreme point. -/
lemma not_extreme {c : ℝ} (hc : 99 / 100 ≤ c) {z : ℂ} (hz : z ∈ capBody c)
    (hlt : z.re ^ 2 + z.im ^ 2 < 1) :
    ∃ v : ℂ, v ≠ 0 ∧ z + v ∈ capBody c ∧ z - v ∈ capBody c := by
  have key : ∀ v : ℂ, v.re ^ 2 + v.im ^ 2 = 1 → ∀ δ : ℝ, 0 < δ →
      3 * δ ≤ 1 - (z.re ^ 2 + z.im ^ 2) → δ * |v.re| ≤ c - z.re → δ * |v.im| ≤ c - z.im →
      δ * |-(3 / 5) * v.re + 4 / 5 * v.im| ≤ c - (-(3 / 5) * z.re + 4 / 5 * z.im) →
      ∃ v : ℂ, v ≠ 0 ∧ z + v ∈ capBody c ∧ z - v ∈ capBody c := by
    intro v hv δ hδ hδ1 h1 h2 h3
    refine ⟨δ • v, ?_, ?_, ?_⟩
    · intro h0
      rcases smul_eq_zero.1 h0 with h0 | h0
      · linarith
      · rw [h0] at hv; simp at hv
    · exact move_mem hz hv hδ1 h1 h2 h3 (by rw [abs_of_pos hδ])
    · rw [sub_eq_add_neg, ← neg_smul]
      exact move_mem hz hv hδ1 h1 h2 h3 (by rw [abs_neg, abs_of_pos hδ])
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
  have hs0 : 0 < (1 - (z.re ^ 2 + z.im ^ 2)) / 3 := by linarith
  rcases eq_or_lt_of_le hz2 with e | l2
  · -- on the chord `Re z = c`: move along `i`
    have l3 : z.im < c := by nlinarith
    have l4 : -(3 / 5) * z.re + 4 / 5 * z.im < c := by nlinarith
    set δ := min ((1 - (z.re ^ 2 + z.im ^ 2)) / 3) (min (c - z.im)
      (c - (-(3 / 5) * z.re + 4 / 5 * z.im)))
    have d1 : δ ≤ (1 - (z.re ^ 2 + z.im ^ 2)) / 3 := min_le_left _ _
    have d2 : δ ≤ c - z.im := (min_le_right _ _).trans (min_le_left _ _)
    have d3 : δ ≤ c - (-(3 / 5) * z.re + 4 / 5 * z.im) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have d0 : 0 < δ := lt_min hs0 (lt_min (by linarith) (by linarith))
    refine key Complex.I (by simp) δ d0 (by linarith) (by simp; linarith) (by simp; linarith) ?_
    norm_num
    nlinarith
  rcases eq_or_lt_of_le hz3 with e | l3
  · -- on the chord `Im z = c`: move along `1`
    have l4 : -(3 / 5) * z.re + 4 / 5 * z.im < c := by nlinarith
    set δ := min ((1 - (z.re ^ 2 + z.im ^ 2)) / 3) (min (c - z.re)
      (c - (-(3 / 5) * z.re + 4 / 5 * z.im)))
    have d1 : δ ≤ (1 - (z.re ^ 2 + z.im ^ 2)) / 3 := min_le_left _ _
    have d2 : δ ≤ c - z.re := (min_le_right _ _).trans (min_le_left _ _)
    have d3 : δ ≤ c - (-(3 / 5) * z.re + 4 / 5 * z.im) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have d0 : 0 < δ := lt_min hs0 (lt_min (by linarith) (by linarith))
    refine key 1 (by simp) δ d0 (by linarith) (by simp; linarith) (by simp; linarith) ?_
    norm_num
    nlinarith
  · -- otherwise move along `(4 + 3i)/5`, parallel to the third chord
    set δ := min ((1 - (z.re ^ 2 + z.im ^ 2)) / 3) (min (c - z.re) (c - z.im))
    have d1 : δ ≤ (1 - (z.re ^ 2 + z.im ^ 2)) / 3 := min_le_left _ _
    have d2 : δ ≤ c - z.re := (min_le_right _ _).trans (min_le_left _ _)
    have d3 : δ ≤ c - z.im := (min_le_right _ _).trans (min_le_right _ _)
    have d0 : 0 < δ := lt_min hs0 (lt_min (by linarith) (by linarith))
    refine key ⟨4 / 5, 3 / 5⟩ (by norm_num) δ d0 (by linarith) ?_ ?_ ?_
    · norm_num; nlinarith
    · norm_num; nlinarith
    · norm_num; linarith

/-- Strict convexity of the disc: a point of the unit circle is the midpoint of two points of
the closed disc only if they coincide. -/
lemma eq_of_midpoint {q x y : ℂ} (hq : q.re ^ 2 + q.im ^ 2 = 1) (hx : x.re ^ 2 + x.im ^ 2 ≤ 1)
    (hy : y.re ^ 2 + y.im ^ 2 ≤ 1) (hre : x.re + y.re = 2 * q.re) (him : x.im + y.im = 2 * q.im) :
    x = y := by
  have h : (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 ≤ 0 := by
    have e : (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 = 2 * (x.re ^ 2 + x.im ^ 2) +
        2 * (y.re ^ 2 + y.im ^ 2) - ((x.re + y.re) ^ 2 + (x.im + y.im) ^ 2) := by ring
    rw [e, hre, him]
    nlinarith
  have h1 : (x.re - y.re) ^ 2 = 0 := by nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
  have h2 : (x.im - y.im) ^ 2 = 0 := by nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
  apply Complex.ext
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

lemma dot_lt_one {u v : ℂ} (hu : u.re ^ 2 + u.im ^ 2 = 1) (hv : v.re ^ 2 + v.im ^ 2 = 1)
    (hne : u ≠ v) : u.re * v.re + u.im * v.im < 1 := by
  by_contra h
  push Not at h
  apply hne
  have h1 : (u.re - v.re) ^ 2 = 0 := by nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]
  have h2 : (u.im - v.im) ^ 2 = 0 := by nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]
  apply Complex.ext
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- The unit vectors `u` with support value `h_K(u) ≤ c` are exactly the three cap normals. -/
lemma dir_cases {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {u : ℂ} (hu : u.re ^ 2 + u.im ^ 2 = 1)
    (h : ∀ z ∈ capBody c, z.re * u.re + z.im * u.im ≤ c) :
    u = 1 ∨ u = Complex.I ∨ u = wdir := by
  by_contra hne
  push Not at hne
  obtain ⟨n1, n2, n3⟩ := hne
  have k1 := dot_lt_one hu (by norm_num) n1
  have k2 := dot_lt_one hu (by norm_num) n2
  have k3 := dot_lt_one hu (by norm_num [wdir]) n3
  norm_num [wdir] at k1 k2 k3
  set M := max c (max u.re (max u.im (-(3 / 5) * u.re + 4 / 5 * u.im)))
  have hM1 : M < 1 := max_lt hc1 (max_lt k1 (max_lt k2 (by linarith)))
  have hcM : c ≤ M := le_max_left _ _
  have m1 : u.re ≤ M := le_max_of_le_right (le_max_left _ _)
  have m2 : u.im ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have m3 : -(3 / 5) * u.re + 4 / 5 * u.im ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hM0 : 0 < M := lt_of_lt_of_le hc0 hcM
  set r := c / M
  have hr0 : 0 < r := div_pos hc0 hM0
  have hr1 : r ≤ 1 := (div_le_one hM0).2 hcM
  have hrM : r * M = c := div_mul_cancel₀ c hM0.ne'
  have hz : (⟨r * u.re, r * u.im⟩ : ℂ) ∈ capBody c := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (r * u.re) ^ 2 + (r * u.im) ^ 2 ≤ 1
      have : (r * u.re) ^ 2 + (r * u.im) ^ 2 = r ^ 2 * (u.re ^ 2 + u.im ^ 2) := by ring
      rw [this, hu]; nlinarith
    · show r * u.re ≤ c; nlinarith
    · show r * u.im ≤ c; nlinarith
    · show -(3 / 5) * (r * u.re) + 4 / 5 * (r * u.im) ≤ c; nlinarith
  have := h _ hz
  simp only at this
  nlinarith

/-- **No nontrivial affine symmetry.** For `99/100 ≤ c < 1` the only affine self-map `A` of the
plane (not assumed bijective) with `A '' capBody c = capBody c` is the identity. Reflections and
maps of determinant `-1` are included. -/
theorem capBody_rigid {c : ℝ} (hc : 99 / 100 ≤ c) (hc1 : c < 1) (A : ℂ →ᵃ[ℝ] ℂ)
    (hA : A '' capBody c = capBody c) : A = AffineMap.id ℝ ℂ := by
  have hc0 : 0 < c := by linarith
  set α := A.linear 1 with hα
  set β := A.linear Complex.I with hβ
  set γ := A 0 with hγ
  have hform : ∀ z : ℂ, A z = z.re • α + z.im • β + γ := by
    intro z
    have h1 : A z = A.linear z + A 0 := by
      have := congrFun A.decomp z
      simpa using this
    have h2 : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [h1]
    conv_lhs => rw [h2]
    rw [map_add, map_smul, map_smul]
  have hre : ∀ z : ℂ, (A z).re = z.re * α.re + z.im * β.re + γ.re := by
    intro z; rw [hform]; simp
  have him : ∀ z : ℂ, (A z).im = z.re * α.im + z.im * β.im + γ.im := by
    intro z; rw [hform]; simp
  have hmapK : ∀ z ∈ capBody c, A z ∈ capBody c := fun z hz => hA ▸ mem_image_of_mem A hz
  have hpre : ∀ z ∈ capBody c, ∃ p ∈ capBody c, A p = z := fun z hz => by
    rw [← hA] at hz; exact hz
  have memq : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → x ≤ c → y ≤ c → -(3 / 5) * x + 4 / 5 * y ≤ c →
      (⟨x, y⟩ : ℂ) ∈ capBody c := fun x y h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  have coord : ∀ p w : ℂ, A p = w → p.re * α.re + p.im * β.re + γ.re = w.re ∧
      p.re * α.im + p.im * β.im + γ.im = w.im := fun p w h => ⟨by rw [← hre, h], by rw [← him, h]⟩
  -- the linear part is invertible: `0`, `c` and `c i` have preimages in `capBody c`
  obtain ⟨p0, -, e0⟩ := hpre _ (memq 0 0 (by norm_num) (by linarith) (by linarith) (by linarith))
  obtain ⟨p1, -, e1⟩ := hpre _ (memq c 0 (by nlinarith) le_rfl (by linarith) (by linarith))
  obtain ⟨p2, -, e2⟩ := hpre _ (memq 0 c (by nlinarith) (by linarith) le_rfl (by linarith))
  obtain ⟨a0, b0⟩ := coord p0 _ e0
  obtain ⟨a1, b1⟩ := coord p1 _ e1
  obtain ⟨a2, b2⟩ := coord p2 _ e2
  dsimp only at a0 b0 a1 b1 a2 b2
  have hDdet : (α.re * β.im - β.re * α.im) *
      ((p1.re - p0.re) * (p2.im - p0.im) - (p1.im - p0.im) * (p2.re - p0.re)) = c * c := by
    have h11 : (p1.re - p0.re) * α.re + (p1.im - p0.im) * β.re = c := by
      linear_combination a1 - a0
    have h21 : (p1.re - p0.re) * α.im + (p1.im - p0.im) * β.im = 0 := by
      linear_combination b1 - b0
    have h12 : (p2.re - p0.re) * α.re + (p2.im - p0.im) * β.re = 0 := by
      linear_combination a2 - a0
    have h22 : (p2.re - p0.re) * α.im + (p2.im - p0.im) * β.im = c := by
      linear_combination b2 - b0
    linear_combination ((p2.re - p0.re) * α.im + (p2.im - p0.im) * β.im) * h11 + c * h22
      - ((p1.re - p0.re) * α.im + (p1.im - p0.im) * β.im) * h12
  have hD : α.re * β.im - β.re * α.im ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hDdet
    nlinarith
  have hinj : ∀ z z', A z = A z' → z = z' := by
    intro z z' h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [hre z, hre z'] at hr
    rw [him z, him z'] at hi
    have f1 : (α.re * β.im - β.re * α.im) * (z.re - z'.re) = 0 := by
      linear_combination β.im * hr - β.re * hi
    have f2 : (α.re * β.im - β.re * α.im) * (z.im - z'.im) = 0 := by
      linear_combination α.re * hi - α.im * hr
    apply Complex.ext
    · have := (mul_eq_zero.1 f1).resolve_left hD; linarith
    · have := (mul_eq_zero.1 f2).resolve_left hD; linarith
  -- points of the unit circle in `capBody c` are extreme, so `A` maps them to the circle
  have hcirc : ∀ q ∈ capBody c, q.re ^ 2 + q.im ^ 2 = 1 → (A q).re ^ 2 + (A q).im ^ 2 = 1 := by
    intro q hq hq1
    have hAq := hmapK q hq
    by_contra hne
    have hlt := lt_of_le_of_ne hAq.1 hne
    obtain ⟨v, hv0, hvp, hvm⟩ := not_extreme hc hAq hlt
    obtain ⟨p1, hp1, e1⟩ := hpre _ hvp
    obtain ⟨p2, hp2, e2⟩ := hpre _ hvm
    have r1 := congrArg Complex.re e1
    have i1 := congrArg Complex.im e1
    have r2 := congrArg Complex.re e2
    have i2 := congrArg Complex.im e2
    rw [hre] at r1 r2
    rw [him] at i1 i2
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at r1 r2 i1 i2
    have hmid : A ⟨(p1.re + p2.re) / 2, (p1.im + p2.im) / 2⟩ = A q := by
      apply Complex.ext
      · rw [hre ⟨(p1.re + p2.re) / 2, (p1.im + p2.im) / 2⟩]
        dsimp only
        linear_combination (r1 + r2) / 2
      · rw [him ⟨(p1.re + p2.re) / 2, (p1.im + p2.im) / 2⟩]
        dsimp only
        linear_combination (i1 + i2) / 2
    have hmq := hinj _ _ hmid
    have hre' : p1.re + p2.re = 2 * q.re := by rw [← hmq]; dsimp only; ring
    have him' : p1.im + p2.im = 2 * q.im := by rw [← hmq]; dsimp only; ring
    have hpp := eq_of_midpoint hq1 hp1.1 hp2.1 hre' him'
    rw [hpp, e2] at e1
    apply hv0
    linear_combination (-1 / 2 : ℂ) * e1
  -- the conic through five points of the circle: `A` is orthogonal and linear
  have q1 := hcirc _ (memq (-1) 0 (by norm_num) (by linarith) (by linarith) (by linarith))
    (by norm_num)
  have q2 := hcirc _ (memq 0 (-1) (by norm_num) (by linarith) (by linarith) (by linarith))
    (by norm_num)
  have q3 := hcirc _ (memq (3 / 5) (4 / 5) (by norm_num) (by linarith) (by linarith)
    (by linarith)) (by norm_num)
  have q4 := hcirc _ (memq (4 / 5) (3 / 5) (by norm_num) (by linarith) (by linarith)
    (by linarith)) (by norm_num)
  have q5 := hcirc _ (memq (3 / 5) (-4 / 5) (by norm_num) (by linarith) (by linarith)
    (by linarith)) (by norm_num)
  rw [hre, him] at q1 q2 q3 q4 q5
  dsimp only at q1 q2 q3 q4 q5
  have T1 : α.re * β.re + α.im * β.im = 0 := by
    linear_combination (-5 / 48) * q1 + (5 / 8) * q2 + (-25 / 32) * q3 + (25 / 24) * q4
      + (-25 / 32) * q5
  have T2 : α.re * γ.re + α.im * γ.im = 0 := by
    linear_combination (-11 / 48) * q1 + (-1 / 12) * q2 + (-25 / 96) * q3 + (5 / 12) * q4
      + (5 / 32) * q5
  have T3 : β.re * γ.re + β.im * γ.im = 0 := by
    linear_combination (1 / 16) * q1 + (-3 / 8) * q2 + (25 / 32) * q3 + (-5 / 8) * q4
      + (5 / 32) * q5
  have T4 : α.re ^ 2 + α.im ^ 2 = β.re ^ 2 + β.im ^ 2 := by
    linear_combination (5 / 12) * q1 + (-5 / 12) * q2 + (-25 / 12) * q3 + (25 / 12) * q4
  have T5 : α.re ^ 2 + α.im ^ 2 + (γ.re ^ 2 + γ.im ^ 2) = 1 := by
    linear_combination (13 / 24) * q1 + (-1 / 6) * q2 + (-25 / 48) * q3 + (5 / 6) * q4
      + (5 / 16) * q5
  have hγre : γ.re = 0 := by
    have : (α.re * β.im - β.re * α.im) * γ.re = 0 := by
      linear_combination β.im * T2 - α.im * T3
    exact (mul_eq_zero.1 this).resolve_left hD
  have hγim : γ.im = 0 := by
    have : (α.re * β.im - β.re * α.im) * γ.im = 0 := by
      linear_combination α.re * T3 - β.re * T2
    exact (mul_eq_zero.1 this).resolve_left hD
  have hα1 : α.re ^ 2 + α.im ^ 2 = 1 := by
    linear_combination T5 - γ.re * hγre - γ.im * hγim
  have hβ1 : β.re ^ 2 + β.im ^ 2 = 1 := by linear_combination hα1 - T4
  have hip : ∀ z w : ℂ, (A z).re * (A w).re + (A z).im * (A w).im =
      z.re * w.re + z.im * w.im := by
    intro z w
    rw [hre z, hre w, him z, him w, hγre, hγim]
    linear_combination (z.re * w.re) * hα1 + (z.re * w.im + z.im * w.re) * T1
      + (z.im * w.im) * hβ1
  -- `A` permutes the three cap normals, and preserves their inner products
  have hdir : ∀ u : ℂ, u.re ^ 2 + u.im ^ 2 = 1 → (∀ z ∈ capBody c, z.re * u.re + z.im * u.im ≤ c) →
      A u = 1 ∨ A u = Complex.I ∨ A u = wdir := by
    intro u hu hK
    refine dir_cases hc0 hc1 (by linear_combination hip u u + hu) ?_
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hpre z hz
    rw [hip p u]
    exact hK p hp
  have d1 := hdir 1 (by norm_num) (fun z hz => by simpa using hz.2.1)
  have d2 := hdir Complex.I (by norm_num) (fun z hz => by simpa using hz.2.2.1)
  have d3 := hdir wdir (by norm_num [wdir]) (fun z hz => by
    have := hz.2.2.2
    simp only [wdir]
    linarith)
  have i12 := hip 1 Complex.I
  have i13 := hip 1 wdir
  have i23 := hip Complex.I wdir
  have key : A 1 = 1 ∧ A Complex.I = Complex.I := by
    rcases d1 with h1 | h1 | h1 <;> rcases d2 with h2 | h2 | h2 <;>
      rcases d3 with h3 | h3 | h3 <;>
      first
        | exact ⟨h1, h2⟩
        | (simp only [h1, h2, h3] at i12 i13 i23
           first
            | (norm_num [wdir] at i12; done)
            | norm_num [wdir] at i13)
  obtain ⟨k1, k2⟩ := key
  have hγ0 : γ = 0 := Complex.ext hγre hγim
  have hα' : α = 1 := by
    have := hform 1
    rw [k1, hγ0] at this
    simpa using this.symm
  have hβ' : β = Complex.I := by
    have := hform Complex.I
    rw [k2, hγ0] at this
    simpa using this.symm
  apply AffineMap.ext
  intro z
  rw [hform, hα', hβ', hγ0]
  apply Complex.ext <;> simp

/-- **Corollary 93 (b)**, bodies without affine symmetry: for every `ε > 0` there is a planar
convex body `K` (convex, compact, with interior points) with `δ(K, B) < 1 + ε` whose only affine
self-map `A` with `A '' K = K` is the identity. -/
theorem exists_asymmetric_near_disc (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set ℂ, Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
      Robust.BMClose K (closedBall 0 1) ε ∧
      ∀ A : ℂ →ᵃ[ℝ] ℂ, A '' K = K → A = AffineMap.id ℝ ℂ := by
  set r := (1 + ε)⁻¹ with hr
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set c := max (99 / 100) ((1 + r) / 2) with hcdef
  have hc : 99 / 100 ≤ c := le_max_left _ _
  have hc1 : c < 1 := max_lt (by norm_num) (by linarith)
  have hcr : r < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hc0 : 0 < c := by linarith
  have hinv : c⁻¹ < 1 + ε := by
    rw [inv_lt_comm₀ hc0 (by linarith)]
    exact hcr
  exact ⟨capBody c, convex_capBody c, isCompact_capBody c, interior_capBody_nonempty hc0 hc1.le,
    capBody_bmclose hc0 hc1.le hinv, fun A hA => capBody_rigid hc hc1 A hA⟩

/-- **Corollary 93 (b)**, bodies without affine symmetry are completely mixable: for every
`δ > 0` there is a planar convex body `K` with `δ(K, B) < 1 + δ`, without any nontrivial affine
symmetry, such that `U(K)` is `n`-completely mixable for every `n ≥ 3`. -/
theorem asymmetric_cm (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set ℂ, Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
      Robust.BMClose K (closedBall 0 1) δ ∧
      (∀ A : ℂ →ᵃ[ℝ] ℂ, A '' K = K → A = AffineMap.id ℝ ℂ) ∧
      ∀ n, 3 ≤ n → CompletelyMixable n (unifSet K) := by
  obtain ⟨ε, hε, hcm⟩ := RobustUncond.cor93b_uncond
  obtain ⟨K, h1, h2, h3, ⟨T, z, t, ht1, ht2, hs1, hs2⟩, h5⟩ :=
    exists_asymmetric_near_disc (min δ ε) (lt_min hδ hε)
  refine ⟨K, h1, h2, h3, ⟨T, z, t, ht1, ?_, hs1, hs2⟩, h5, fun n hn => hcm K h1 h2
    ⟨T, z, t, ht1, ?_, hs1, hs2⟩ n hn⟩
  · linarith [min_le_left δ ε]
  · linarith [min_le_right δ ε]

/-- **Corollary 93 (b), second sentence**, the named members together: the regular `k`-gons for
all large `k`, every ellipse, and (arbitrarily close to the disc) bodies without any nontrivial
affine symmetry are `n`-completely mixable for every `n ≥ 3`. -/
theorem cor93b_named :
    (∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ n, 3 ≤ n → CompletelyMixable n (unifSet (PolyB.poly k))) ∧
    (∀ T : ℂ ≃ᵃ[ℝ] ℂ, ∀ n, 3 ≤ n → CompletelyMixable n (unifSet (T '' closedBall (0 : ℂ) 1))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ K : Set ℂ, Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
      Robust.BMClose K (closedBall 0 1) δ ∧
      (∀ A : ℂ →ᵃ[ℝ] ℂ, A '' K = K → A = AffineMap.id ℝ ℂ) ∧
      ∀ n, 3 ≤ n → CompletelyMixable n (unifSet K)) :=
  ⟨poly_eventually, ellipse_cm, asymmetric_cm⟩

end Mixes.RobustPoly
