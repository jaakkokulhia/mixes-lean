import Mixes.KPlusGen
import Mixes.Combined

/-!
# Corollary 80 (a): every clause of Theorem 79 for the generated class

Corollary 80 (a) (`g:cor:more`) says that Theorem 79 (`g:thm:class`) holds also for the class
generated from the points, the balls and the bodies of Corollary 64 (b) (`KPlusGen.KPlusH`).
Theorem 79 has five clauses; `KPlusGen.thm79H` and `thm79H_completelyMixable` give the scaling
property and complete mixability for `n ≥ max(2, d + 1)`. Here all clauses are stated for
`KPlusH`, as `Combined.res79` states them for `𝒦⁺`:

* `thm79_KPlusH`: (1) `𝒦 ⊂ 𝒦⁺ ⊂ KPlusH`; (2) `KPlusH` is closed under joins of any dimensions;
  (3) every member of dimension `d` has the scaling property with constant `d + 1`; (4) its
  uniform distribution is `n`-completely mixable for every `n ≥ d + 1` (`n ≥ 1`); (5) the uniform
  distribution on a cone over a member is `n`-completely mixable exactly for `n ≥ d + 1`, `d` the
  dimension of the cone (Theorem 43 through `Combined.res43`);
* `cone_cm_iff_of_mem`: clause (5) for a member in any space, through a linear bijection onto
  `ℝ^m`;
* `paraboloid_mem`: the paraboloid of revolution `{(s, x) : |x|² ≤ s ≤ 1}` of dimension
  `d = k + 1 ≥ 3` is a member (constructor `homot` through `KPlusH.homot_mono`, profile `√s`);
  `paraboloid_eq` identifies the set; `paraboloid_scaling`, `paraboloid_completelyMixable`;
* `cone_halfBall_cm_iff`, `cone_paraboloid_cm_iff`: the cones over the half-ball and over the
  paraboloid of dimension `k + 1 ≥ 3` are `n`-completely mixable exactly for `n ≥ k + 3`.
-/

open MeasureTheory Set Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Mixes.KPlusCone

open Peel ScaledB KPlusGen

/-- A member of the generated class of dimension `0` is a point mass. -/
lemma kPlusH_dim_zero {X : Sp} {μ : Measure X.carrier} {d : ℕ} (h : KPlusH X μ d) :
    d = 0 → ∃ x, μ = Measure.dirac x := by
  induction h with
  | point X => exact fun _ => ⟨0, rfl⟩
  | ball j hj => exact fun h => absurd h (by omega)
  | affine h M hM b ih =>
    intro hd
    obtain ⟨x, rfl⟩ := ih hd
    exact ⟨M x + b, Measure.map_dirac' (by fun_prop) _⟩
  | prod h₁ h₂ ih₁ ih₂ =>
    intro hd
    obtain ⟨x, rfl⟩ := ih₁ (by omega)
    obtain ⟨y, rfl⟩ := ih₂ (by omega)
    exact ⟨(x, y), Measure.dirac_prod_dirac⟩
  | hull => exact fun h => absurd h (by omega)
  | homot => exact fun h => absurd h (by omega)

/-- A member of dimension `d` is `n`-completely mixable for every `n ≥ d + 1`, `n ≥ 1`. -/
theorem completelyMixable_H {X : Sp} {μ : Measure X.carrier} {d : ℕ} (h : KPlusH X μ d)
    {n : ℕ} (hn : 1 ≤ n) (hdn : d + 1 ≤ n) : CompletelyMixable n μ := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · obtain ⟨x, rfl⟩ := kPlusH_dim_zero h (by omega)
    exact Combined.completelyMixable_one_dirac x
  · exact thm79H_completelyMixable h h2 hdn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- **Theorem 79, cones, for the generated class.** If `B ⊆ ℝ^m` is compact with nonempty
interior and `U(B)` is a member of `KPlusH` of dimension `m`, then the uniform distribution on
the cone `K = coneSet L B` over `F = L⁻¹({1} × B)` (dimension `d = m + 1`) is `n`-completely
mixable (`n ≥ 1`) exactly for `n ≥ d + 1`. -/
theorem cone_cm_iff {m : ℕ} {B : Set (Fin m → ℝ)} (hBc : IsCompact B)
    (hBi : (interior B).Nonempty) (hB : KPlusH (KPlusIncl.spF m) (unifSet B) m)
    (L : V ≃L[ℝ] ℝ × (Fin m → ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    CompletelyMixable n (unifSet (coneSet L B)) ↔ m + 1 + 1 ≤ n := by
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  have hB0 : volume B ≠ 0 :=
    (lt_of_lt_of_le (isOpen_interior.measure_pos volume hBi)
      (measure_mono interior_subset)).ne'
  have hBt : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  have hsc : ScalingProperty (unifSet B) ((m : ℝ) + 1) := by
    have := (thm79H hB).2
    exact_mod_cast this
  have hF : ScalingProperty (sliceUnif L B 1) ((m : ℝ) + 1) :=
    (ConeMix.scalingProperty_sliceUnif_iff L).2 hsc
  constructor
  · intro h
    have e : scaledTranslate 0 1 (coneSet L B) = coneSet L B := by
      ext x; simp [scaledTranslate]
    rw [← e] at h
    have := cone_completelyMixable_le L hBm hB0 hBt 0 hn h
    omega
  · intro hle
    have hK := (Combined.res43 L hBm hB0 hBt hBc.isBounded hF (n := n) (by omega)).2.2
    have hmax : max ((m : ℝ) + 2) (((m : ℝ) + 1) * ((m : ℝ) + 2) / ((m : ℝ) + 1)) =
        (m : ℝ) + 2 := by
      rw [mul_div_cancel_left₀ _ (by positivity), max_self]
    rw [hmax] at hK
    obtain ⟨Φ, -, hmix⟩ := hK n (by omega)
    have hP := hmix (fun _ => 1) (fun _ => 0) (fun _ => zero_le_one)
      ⟨⟨0, by omega⟩, one_ne_zero⟩ (fun _ => by
        simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        exact_mod_cast hle)
    simp only [ConeMix.unifScaled_zero_one] at hP
    exact ⟨_, hP⟩

/-- **Theorem 79 for the generated class** (Corollary 80 (a), `g:cor:more`, with every clause of
`g:thm:class`).
(1) `𝒦 ⊂ 𝒦⁺ ⊂ KPlusH`.
(2) `KPlusH` is closed under joins of any dimensions `k₀, k₁ ≥ 1`.
(3) Every member of dimension `d` has the scaling property with constant `d + 1`.
(4) Its uniform distribution is `n`-completely mixable for every `n ≥ d + 1` (`n ≥ 1`).
(5) If `K = coneSet L B ⊆ V` is the cone over a member `F = L⁻¹({1} × B)` (`B ⊆ ℝ^m` compact convex
with nonempty interior, `U(B)` in `KPlusH` with dimension `m`; `K` has dimension `d = m + 1`), then
`U(K)` is `n`-completely mixable (`n ≥ 1`) exactly for `n ≥ d + 1`. -/
theorem thm79_KPlusH :
    (∀ (d : ℕ) (K : Set (Fin d → ℝ)), ClassK.InK d K →
      KPlusH (KPlusIncl.spF d) (unifSet K) d) ∧
    (∀ (X : Sp) (μ : Measure X.carrier) (d : ℕ), KPlus X μ d → KPlusH X μ d) ∧
    (∀ (X : Fin 2 → Sp) (F : (j : Fin 2) → Set (X j).carrier), (∀ j, IsCompact (F j)) →
      (∀ j, Convex ℝ (F j)) → (∀ j, (interior (F j)).Nonempty) →
      (∀ j, KPlusH (X j) (unifSet (F j)) (finrank ℝ (X j).carrier)) →
      (∀ j, 1 ≤ finrank ℝ (X j).carrier) →
      KPlusH (Sp.hull X) (unifSet (convexHull ℝ (({(0:ℝ)} ×ˢ {y | y 0 ∈ F 0 ∧ y 1 = 0}) ∪
        ({(1:ℝ)} ×ˢ {y | y 0 = 0 ∧ y 1 ∈ F 1}))))
        (1 + ∑ j, finrank ℝ (X j).carrier)) ∧
    (∀ (X : Sp) (μ : Measure X.carrier) (d : ℕ), KPlusH X μ d →
      IsProbabilityMeasure μ ∧ ScalingProperty μ (d + 1)) ∧
    (∀ (X : Sp) (μ : Measure X.carrier) (d : ℕ), KPlusH X μ d →
      ∀ n : ℕ, 1 ≤ n → d + 1 ≤ n → CompletelyMixable n μ) ∧
    (∀ (m : ℕ) (B : Set (Fin m → ℝ)), IsCompact B → Convex ℝ B → (interior B).Nonempty →
      KPlusH (KPlusIncl.spF m) (unifSet B) m → ∀ (L : V ≃L[ℝ] ℝ × (Fin m → ℝ)) (n : ℕ),
      1 ≤ n → (CompletelyMixable n (unifSet (coneSet L B)) ↔ m + 1 + 1 ≤ n)) :=
  ⟨fun _ _ hK => KPlus.toH (KPlusIncl.inK_subset_kPlus hK), fun _ _ _ h => KPlus.toH h,
    fun X F hF hFc hFi hK hk => KPlusH.join X F hF hFc hFi hK hk, fun _ _ _ h => thm79H h,
    fun _ _ _ h _ hn hdn => completelyMixable_H h hn hdn,
    fun _ _ hBc _ hBi hB L _ hn => cone_cm_iff hBc hBi hB L hn⟩

/-- A full-dimensional member `F ⊆ X`, carried to `ℝ^m` by a linear bijection `A`, is a member
of `KPlusH` in `ℝ^m` (constructor `affine`). -/
theorem mem_spF {X : Sp} {F : Set X.carrier} {m : ℕ} (hF : KPlusH X (unifSet F) m)
    (A : X.carrier ≃L[ℝ] (Fin m → ℝ)) :
    KPlusH (KPlusIncl.spF m) (unifSet (A '' F)) m := by
  have h := KPlusH.affine (Y := KPlusIncl.spF m) hF (A : X.carrier →L[ℝ] (Fin m → ℝ))
    A.injective 0
  have e : (fun x => (A : X.carrier →L[ℝ] (Fin m → ℝ)) x + 0) = (A : X.carrier → Fin m → ℝ) := by
    funext x; simp
  rw [e] at h
  rw [Combined.unifSet_image_equiv]
  exact h

/-- **Theorem 79, cones, for a member in any space**: if `F ⊆ X` is compact with nonempty
interior and `U(F)` is a member of `KPlusH` of dimension `m = dim X`, `A : X → ℝ^m` a linear
bijection, then the cone over the affine copy `L⁻¹({1} × A F)` of `F` (dimension `m + 1`) is
`n`-completely mixable (`n ≥ 1`) exactly for `n ≥ m + 2`. -/
theorem cone_cm_iff_of_mem {X : Sp} {F : Set X.carrier} {m : ℕ} (hFc : IsCompact F)
    (hFi : (interior F).Nonempty) (hF : KPlusH X (unifSet F) m)
    (A : X.carrier ≃L[ℝ] (Fin m → ℝ)) (L : V ≃L[ℝ] ℝ × (Fin m → ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    CompletelyMixable n (unifSet (coneSet L (A '' F))) ↔ m + 1 + 1 ≤ n := by
  refine cone_cm_iff (hFc.image A.continuous) ?_ (mem_spF hF A) L hn
  obtain ⟨x, hx⟩ := hFi
  refine ⟨A x, ?_⟩
  show A.toHomeomorph x ∈ interior (A.toHomeomorph '' F)
  rw [← A.toHomeomorph.image_interior]
  exact ⟨x, hx, rfl⟩

/-! ## The paraboloid of revolution -/

section Paraboloid

variable (k : ℕ)

/-- The paraboloid of revolution `{(s, x) ∈ ℝ × ℝ^k : |x|² ≤ s ≤ 1}` (level first; `d = k + 1`),
as the body of Corollary 64 (b) with `F` the unit ball and the profile `r(s) = √s`. -/
def paraboloid : Set (ℝ × (Fin 1 → EuclideanSpace ℝ (Fin k))) :=
  bodyL (diagMap (V := fun _ : Fin 1 => EuclideanSpace ℝ (Fin k)) fun _ => Real.sqrt)
    (fun s => (0 : Fin 1 → EuclideanSpace ℝ (Fin k)) + s • (0 : Fin 1 → EuclideanSpace ℝ (Fin k)))
    (univ.pi fun _ => Metric.closedBall 0 1)

/-- The body `paraboloid k` is the paraboloid `{(s, x) : |x|² ≤ s ≤ 1}`. -/
theorem paraboloid_eq : paraboloid k = {p | ‖p.2 0‖ ^ 2 ≤ p.1 ∧ p.1 ≤ 1} := by
  ext ⟨s, x⟩
  constructor
  · rintro ⟨⟨s', y⟩, ⟨hs, hy⟩, he⟩
    simp only [secL, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hy0 : ‖y 0‖ ≤ 1 := by simpa using hy 0 (mem_univ _)
    have hr2 : Real.sqrt s' ^ 2 = s' := Real.sq_sqrt hs.1
    refine ⟨?_, hs.2⟩
    simp only [diagMap, smul_zero, add_zero, zero_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg s')]
    have : (Real.sqrt s' * ‖y 0‖) ^ 2 ≤ Real.sqrt s' ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hy0)
    nlinarith
  · rintro ⟨h0, h1⟩
    simp only at h0 h1
    have hs0 : 0 ≤ s := (sq_nonneg _).trans h0
    have hR0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
    have hR2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
    have hxR : ‖x 0‖ ≤ Real.sqrt s := by nlinarith [norm_nonneg (x 0)]
    refine ⟨(s, fun _ => (Real.sqrt s)⁻¹ • x 0), ⟨⟨hs0, h1⟩, fun j _ => ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg hR0]
      rcases hR0.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [inv_mul_le_iff₀ h, mul_one]; exact hxR
    · simp only [secL, smul_zero, add_zero, zero_add, Prod.mk.injEq, true_and]
      funext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      show Real.sqrt s • ((Real.sqrt s)⁻¹ • x 0) = x 0
      rcases hR0.eq_or_lt with h | h
      · have hx0 : ‖x 0‖ = 0 := le_antisymm (h ▸ hxR) (norm_nonneg _)
        rw [norm_eq_zero] at hx0
        simp [hx0]
      · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

lemma concaveOn_sqrt01 : ConcaveOn ℝ (Icc 0 1) Real.sqrt :=
  Real.strictConcaveOn_sqrt.concaveOn.subset Icc_subset_Ici_self (convex_Icc 0 1)

lemma monotoneOn_sqrt01 : MonotoneOn Real.sqrt (Icc 0 1) :=
  fun _ _ _ _ hab => Real.sqrt_le_sqrt hab

/-- The paraboloid is a convex body (`convexBody_bodyL`). -/
lemma convexBody_paraboloid :
    Convex ℝ (paraboloid k) ∧ IsCompact (paraboloid k) ∧ (interior (paraboloid k)).Nonempty :=
  convexBody_bodyL (V := fun _ : Fin 1 => EuclideanSpace ℝ (Fin k))
    (F := fun _ => Metric.closedBall 0 1) (fun _ => isCompact_closedBall _ _)
    (fun _ => convex_closedBall _ _) (fun _ => interior_ball_nonempty k)
    (fun _ => centroid_ball k) (r := fun _ => Real.sqrt) (fun _ => Real.continuous_sqrt)
    (fun _ => concaveOn_sqrt01) (fun _ s _ => Real.sqrt_nonneg s)
    (fun _ _ hs => Real.sqrt_pos.2 hs.1) 0 0

/-- **Corollary 80 (a)**, a member: for `k ≥ 2` the paraboloid of revolution
`{(s, x) : |x|² ≤ s ≤ 1}` of dimension `d = k + 1 ≥ 3` is in the generated class, with dimension
`d` (constructor `homot` through `KPlusH.homot_mono`: `F` the unit ball of `ℝ^k`, with the scaling
property with constant `2 ≤ (d + 1)/2` by Theorem 51, and the non-decreasing concave profile
`r(s) = √s`). -/
theorem paraboloid_mem (hk : 2 ≤ k) : KPlusH (XH k) (unifSet (paraboloid k)) (k + 1) := by
  have hm : (2:ℝ) ≤ (((finrank ℝ (Sp.euc k).carrier + 1 : ℕ) : ℝ) + 1) / 2 := by
    rw [finrank_euc]; push_cast
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h := KPlusH.homot_mono (Sp.euc k) (Metric.closedBall 0 1) (isCompact_closedBall _ _)
    (convex_closedBall _ _) (interior_ball_nonempty k) (centroid_ball k) 2 zero_le_two hm
    (Ball.ball_scalingProperty k) Real.sqrt Real.continuous_sqrt concaveOn_sqrt01
    monotoneOn_sqrt01 (fun s _ => Real.sqrt_nonneg s) (fun s hs => Real.sqrt_pos.2 hs.1) 0 0
    (by rw [finrank_euc]; omega)
  rw [finrank_euc] at h
  exact h

/-- The paraboloid of dimension `d = k + 1 ≥ 3` has the scaling property with constant
`d + 1 = k + 2` (`thm79H`). -/
theorem paraboloid_scaling (hk : 2 ≤ k) :
    ScalingProperty (unifSet (paraboloid k)) ((k:ℝ) + 2) := by
  have h := (thm79H (paraboloid_mem k hk)).2
  convert h using 1
  push_cast
  ring

/-- The paraboloid of dimension `d = k + 1 ≥ 3` is `n`-completely mixable for every
`n ≥ d + 1 = k + 2`. -/
theorem paraboloid_completelyMixable (hk : 2 ≤ k) {n : ℕ} (hn : k + 2 ≤ n) :
    CompletelyMixable n (unifSet (paraboloid k)) :=
  thm79H_completelyMixable (paraboloid_mem k hk) (by omega) (by omega)

/-- **Theorem 79, cones, for the paraboloid**: for `k ≥ 2`, a linear bijection
`A : ℝ × ℝ^k → ℝ^{k+1}` and linear coordinates `L` of `V`, the cone over the affine copy
`L⁻¹({1} × A P)` of the paraboloid `P` (dimension `k + 2`) is `n`-completely mixable (`n ≥ 1`)
exactly for `n ≥ k + 3`. -/
theorem cone_paraboloid_cm_iff (hk : 2 ≤ k) (A : (XH k).carrier ≃L[ℝ] (Fin (k + 1) → ℝ))
    (L : V ≃L[ℝ] ℝ × (Fin (k + 1) → ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    CompletelyMixable n (unifSet (coneSet L (A '' paraboloid k))) ↔ k + 3 ≤ n := by
  obtain ⟨-, hc, hi⟩ := convexBody_paraboloid k
  rw [cone_cm_iff_of_mem hc hi (paraboloid_mem k hk) A L hn]

/-- **Theorem 79, cones, for the half-ball**: for `k ≥ 2` the cone over an affine copy of the
half-ball of dimension `k + 1` is `n`-completely mixable (`n ≥ 1`) exactly for `n ≥ k + 3`. -/
theorem cone_halfBall_cm_iff (hk : 2 ≤ k) (A : (XH k).carrier ≃L[ℝ] (Fin (k + 1) → ℝ))
    (L : V ≃L[ℝ] ℝ × (Fin (k + 1) → ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    CompletelyMixable n (unifSet (coneSet L (A '' halfBall k))) ↔ k + 3 ≤ n := by
  obtain ⟨-, hc, hi⟩ := convexBody_halfBall k
  rw [cone_cm_iff_of_mem hc hi (halfBall_mem k hk) A L hn]

/-- The linear bijections `A` of the two statements above exist. -/
lemma exists_equiv_XH : Nonempty ((XH k).carrier ≃L[ℝ] (Fin (k + 1) → ℝ)) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_XH, Module.finrank_fin_fun])⟩

end Paraboloid

end Mixes.KPlusCone
