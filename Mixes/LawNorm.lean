import Mixes.NormAtom

/-!
# Law-determined norms of the revised paper: regression lemmas

The revised paper defines a law-determined norm as in Wang (2015), Definition 5; the class
`NormAtom.IsLawNorm` now has the monotonicity field `mono`. This file checks the corrected class
against the examples of the paper (Section 27, opening paragraph).

* `isLawNorm_lp`: for `1 ≤ p ≤ ∞` the `L^p` norm of a law is a law-determined norm, so the class
  is not empty (`isLawNorm_l1`: `E|X|`; `isLawNorm_linf`: the `L^∞` norm).
* Example A. `normA`: `N(Z) = E|Z|` if `Z` takes finitely many values, `∞` otherwise.
  `normA_isLawNormV14`: it satisfies the three fields of the first version (`IsLawNormV14`);
  `normA_not_mono`, `normA_not_isLawNorm`: it is not monotone, so it is not in the corrected
  class. `exA_cx`: `F = ⅓δ₀ + ⅔U[1, 2]` satisfies (`nc:eq:cx`) for `n = 3`, `μ = 1`;
  `exA_normA_pos`, `exA_normA_neg`: at `t = 1` the first inequality of (`nc:eq:norm`) reads
  `∞ ≤ 2 · ⅓`; `not_H_shmalo26b_v14`: the first version's hypothesis `H_shmalo26b_v14` is false.
* Remark `nc:rem:classes`. `meanCond_of_normIneqs`: the norm inequalities (`nc:eq:norm`) (through
  the `L^∞` norm alone) imply the mean condition (`eq:meancond`) for a law whose support has the
  ends `a` and `b`; `completelyMixable_of_normIneqs_mono`: hence they are sufficient for
  non-increasing densities, by Corollary `m:cor:general`.
-/

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

namespace Mixes.LawNorm

open NormAtom

/-! ### The `L^p` norms -/

/-- The `L^p` norm of a law: `‖X‖_p` for `X ∼ L`. -/
def lpNorm (p : ℝ≥0∞) (L : Measure ℝ) : ℝ≥0∞ := eLpNorm id p L

lemma eq_dirac_zero_of_ae {L : Measure ℝ} [IsProbabilityMeasure L] (h : ∀ᵐ x ∂L, x = 0) :
    L = Measure.dirac 0 := by
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases h0 : (0 : ℝ) ∈ s
  · simp only [h0, Set.indicator_of_mem, Pi.one_apply]
    rw [← prob_compl_eq_zero_iff hs]
    exact measure_mono_null (fun x hx => by rintro rfl; exact hx h0) (ae_iff.1 h)
  · simp only [h0, not_false_eq_true, Set.indicator_of_notMem]
    exact measure_mono_null (fun x hx => by rintro rfl; exact h0 hx) (ae_iff.1 h)

/-- **The `L^p` norms are law-determined norms** (`1 ≤ p ≤ ∞`): they satisfy every field of the
corrected class `IsLawNorm`, monotonicity included. -/
theorem isLawNorm_lp {p : ℝ≥0∞} (hp : 1 ≤ p) : IsLawNorm (lpNorm p) where
  map_mul L _ a := by
    unfold lpNorm
    rw [eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop)]
    have : (id ∘ fun x : ℝ => a * x) = a • (id : ℝ → ℝ) := by funext x; simp
    rw [this, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  triangle P _ := by
    unfold lpNorm
    rw [eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop),
      eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop),
      eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop)]
    exact (eLpNorm_add_le hp : eLpNorm ((Prod.fst : ℝ × ℝ → ℝ) + Prod.snd) p P ≤ _)
  definite L _ h := by
    unfold lpNorm at h
    rw [eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne'] at h
    exact eq_dirac_zero_of_ae h
  mono P _ h := by
    unfold lpNorm
    rw [eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop),
      eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop)]
    refine eLpNorm_mono_ae (by fun_prop) ?_
    filter_upwards [h] with z hz
    simp only [Function.comp_apply, id, Real.norm_eq_abs]
    rw [abs_of_nonneg hz.1, abs_of_nonneg (hz.1.trans hz.2)]
    exact hz.2

/-- **`E|X|` is a law-determined norm** in the corrected sense, so the class is not empty. -/
theorem isLawNorm_l1 : IsLawNorm fun L => ∫⁻ x, ‖x‖ₑ ∂L := by
  have h := isLawNorm_lp (p := 1) le_rfl
  have e : lpNorm 1 = fun L => ∫⁻ x, ‖x‖ₑ ∂L := by
    funext L
    simp only [lpNorm]
    rw [eLpNorm_one_eq_lintegral_eNorm]
    all_goals first | rfl | exact measurable_id.aestronglyMeasurable
  rwa [e] at h

/-- **The `L^∞` norm is a law-determined norm** in the corrected sense. -/
theorem isLawNorm_linf : IsLawNorm (lpNorm ∞) := isLawNorm_lp le_top

/-! ### Example A: the first version and the missing monotonicity -/

/-- The class of the first version (suffix `V14`): absolutely homogeneous, triangle inequality
for every coupling, vanishing only at the point mass at `0`; no monotonicity. -/
structure IsLawNormV14 (N : Measure ℝ → ℝ≥0∞) : Prop where
  map_mul : ∀ (L : Measure ℝ) (a : ℝ), N (L.map fun x => a * x) = ENNReal.ofReal |a| * N L
  triangle : ∀ P : Measure (ℝ × ℝ), IsProbabilityMeasure P →
    N (P.map fun z => z.1 + z.2) ≤ N (P.map Prod.fst) + N (P.map Prod.snd)
  eq_zero_iff : ∀ L : Measure ℝ, IsProbabilityMeasure L → (N L = 0 ↔ L = Measure.dirac 0)

/-- The norm inequalities for all norms of the first version's class. -/
def NormIneqsV14 (n : ℕ) (F : Measure ℝ) (μ : ℝ) : Prop :=
  ∀ N, IsLawNormV14 N → NormCond N n F μ

/-- The hypothesis `H_shmalo26b` of the first version, with its class. -/
def H_shmalo26b_v14 : Prop :=
  ∀ (n : ℕ) (F : Measure ℝ) (μ : ℝ), 2 ≤ n → IsProbabilityMeasure F →
    (∃ R : ℝ, F (Set.Icc (-R) R)ᶜ = 0) → Integrable id F → ∫ x, x ∂F = μ →
    CxCond n F μ → NormIneqsV14 n F μ

/-- A law is carried by a finite set (a random variable that takes finitely many values). -/
def FinCarried {α : Type*} [MeasurableSpace α] (L : Measure α) : Prop :=
  ∃ S : Finset α, L (↑S)ᶜ = 0

lemma FinCarried.map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {L : Measure α} (h : FinCarried L) {f : α → β}
    (hf : Measurable f) : FinCarried (L.map f) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S.image f, ?_⟩
  rw [Measure.map_apply hf (Finset.measurableSet _).compl]
  refine measure_mono_null ?_ hS
  intro x hx hxS
  exact hx (Finset.mem_coe.2 (Finset.mem_image_of_mem f hxS))

/-- The norm of Example A: `N(Z) = E|Z|` if `Z` takes finitely many values, `∞` otherwise. -/
def normA (L : Measure ℝ) : ℝ≥0∞ := if FinCarried L then ∫⁻ x, ‖x‖ₑ ∂L else ∞

lemma finCarried_dirac (c : ℝ) : FinCarried (Measure.dirac c) :=
  ⟨{c}, by
    rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl]
    simp⟩

lemma normA_dirac (c : ℝ) : normA (Measure.dirac c) = ‖c‖ₑ := by
  rw [normA, if_pos (finCarried_dirac c), lintegral_dirac]

/-- **Example A satisfies the first version's class**: homogeneity (for every measure), the
triangle inequality for every coupling, and `N(Z) = 0 ↔ Z = 0`. -/
theorem normA_isLawNormV14 : IsLawNormV14 normA where
  map_mul L a := by
    by_cases ha : a = 0
    · subst ha
      have hmap : L.map (fun x : ℝ => 0 * x) = L univ • Measure.dirac 0 := by
        simp only [zero_mul]; exact Measure.map_const _ _
      have hfc : FinCarried (L.map fun x : ℝ => 0 * x) := by
        rw [hmap]; obtain ⟨S, hS⟩ := finCarried_dirac 0; exact ⟨S, by simp [hS]⟩
      rw [normA, if_pos hfc, hmap]
      simp
    · have hiff : FinCarried (L.map fun x => a * x) ↔ FinCarried L := by
        constructor
        · intro h
          have := h.map (f := fun x => a⁻¹ * x) (by fun_prop)
          rwa [Measure.map_map (by fun_prop) (by fun_prop),
            show ((fun x => a⁻¹ * x) ∘ fun x => a * x) = id by funext x; simp [ha],
            Measure.map_id] at this
        · intro h; exact h.map (by fun_prop)
      unfold normA
      by_cases hL : FinCarried L
      · rw [if_pos (hiff.2 hL), if_pos hL, lintegral_map (by fun_prop) (by fun_prop)]
        simp_rw [eNorm_mul]
        rw [lintegral_const_mul _ (by fun_prop), Real.eNorm_eq_ofReal_abs]
      · rw [if_neg (mt hiff.1 hL), if_neg hL, ENNReal.mul_top (by simpa using ha)]
  triangle P _ := by
    unfold normA
    by_cases h1 : FinCarried (P.map Prod.fst)
    · by_cases h2 : FinCarried (P.map Prod.snd)
      · have hP' : FinCarried P := by
          obtain ⟨S1, hS1⟩ := h1
          obtain ⟨S2, hS2⟩ := h2
          refine ⟨S1 ×ˢ S2, ?_⟩
          rw [Measure.map_apply measurable_fst (Finset.measurableSet _).compl] at hS1
          rw [Measure.map_apply measurable_snd (Finset.measurableSet _).compl] at hS2
          refine measure_mono_null ?_ (measure_union_null hS1 hS2)
          intro z hz
          simp only [Finset.coe_product, mem_compl_iff, mem_prod, not_and_or, mem_union,
            mem_preimage] at hz ⊢
          exact hz
        rw [if_pos (hP'.map (by fun_prop)), if_pos h1, if_pos h2,
          lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) measurable_fst,
          lintegral_map (by fun_prop) measurable_snd, ← lintegral_add_left (by fun_prop)]
        exact lintegral_mono fun z => eNorm_add_le _ _
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
  eq_zero_iff L _ := by
    constructor
    · intro h
      unfold normA at h
      split_ifs at h with hc
      · rw [lintegral_eq_zero_iff (by fun_prop)] at h
        exact eq_dirac_zero_of_ae (h.mono fun x hx => by simpa using hx)
      · exact absurd h ENNReal.top_ne_zero
    · rintro rfl
      rw [normA_dirac]; simp

lemma unifI01' : unifI 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [unifI, if_pos (by norm_num)]; norm_num

lemma unifI12 : unifI 1 2 = volume.restrict (Icc (1 : ℝ) 2) := by
  rw [unifI, if_pos (by norm_num)]; norm_num

lemma not_finCarried_unifI01 : ¬ FinCarried (unifI 0 1) := by
  rintro ⟨S, hS⟩
  have := unifI_isProb 0 1
  rw [prob_compl_eq_zero_iff (Finset.measurableSet _)] at hS
  have h0 : unifI 0 1 ↑S = 0 := by
    rw [unifI01', Measure.restrict_apply (Finset.measurableSet _)]
    exact measure_mono_null inter_subset_left ((Finset.finite_toSet S).measure_zero _)
  rw [h0] at hS
  exact zero_ne_one hS

/-- **Example A is not monotone**: for `U ∼ U[0, 1]` we have `0 ≤ U ≤ 1`, while
`N(1) = 1 < ∞ = N(U)`. -/
theorem normA_not_mono : ∃ P : Measure (ℝ × ℝ), IsProbabilityMeasure P ∧
    (∀ᵐ z ∂P, 0 ≤ z.1 ∧ z.1 ≤ z.2) ∧ normA (P.map Prod.snd) < normA (P.map Prod.fst) := by
  have := unifI_isProb 0 1
  have hm : Measurable fun x : ℝ => (x, (1 : ℝ)) := by fun_prop
  refine ⟨(unifI 0 1).map fun x => (x, 1),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this, ?_, ?_⟩
  · refine (ae_map_iff hm.aemeasurable ?_).2 ?_
    · exact (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
    rw [unifI01']
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hx
  · rw [Measure.map_map measurable_snd hm, Measure.map_map measurable_fst hm]
    have e1 : (Prod.snd ∘ fun x : ℝ => (x, (1 : ℝ))) = fun _ => 1 := rfl
    have e2 : (Prod.fst ∘ fun x : ℝ => (x, (1 : ℝ))) = id := rfl
    rw [e1, e2, Measure.map_id, Measure.map_const, measure_univ, one_smul, normA_dirac,
      normA, if_neg not_finCarried_unifI01]
    simp

/-- **Example A is not in the corrected class.** -/
theorem normA_not_isLawNorm : ¬ IsLawNorm normA := by
  intro h
  obtain ⟨P, hP, hz, hlt⟩ := normA_not_mono
  exact absurd (h.mono P hP hz) (not_le.2 hlt)

/-- The distribution of Example A, `F = ⅓δ₀ + ⅔U[1, 2]`. -/
def exA : Measure ℝ :=
  ENNReal.ofReal (1 / 3) • Measure.dirac 0 + ENNReal.ofReal (2 / 3) • unifI 1 2

lemma exA_isProb : IsProbabilityMeasure exA := by
  have := unifI_isProb 1 2
  constructor
  simp only [exA, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma integrable_exA {g : ℝ → ℝ} (hg : Continuous g) : Integrable g exA := by
  have hU : Integrable g (unifI 1 2) := by
    rw [unifI12]; exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hD : Integrable g (Measure.dirac 0) := integrable_dirac enorm_lt_top
  exact (hD.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hU.smul_measure ENNReal.ofReal_ne_top)

/-- Integrals against `F`: `∫ g dF = ⅓ g(0) + ⅔ ∫₁² g` for continuous `g`. -/
lemma integral_exA {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂exA = 1 / 3 * g 0 + 2 / 3 * ∫ x in (1 : ℝ)..2, g x := by
  have hU : Integrable g (unifI 1 2) := by
    rw [unifI12]; exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hD : Integrable g (Measure.dirac 0) := integrable_dirac enorm_lt_top
  rw [exA, integral_add_measure (hD.smul_measure ENNReal.ofReal_ne_top)
      (hU.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, unifI12, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    integral_Icc_eq_integral_Ioc, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  simp [smul_eq_mul]

lemma exA_ae : ∀ᵐ x ∂exA, x = 0 ∨ x ∈ Icc (1 : ℝ) 2 := by
  rw [exA, ae_add_measure_iff]
  constructor
  · refine Measure.ae_smul_measure ?_ _
    exact (ae_dirac_iff ((measurableSet_singleton 0).union measurableSet_Icc)).2 (Or.inl rfl)
  · refine Measure.ae_smul_measure ?_ _
    rw [unifI12]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact Or.inr hx

lemma exA_bdd : exA (Icc (-2) 2)ᶜ = 0 := by
  refine measure_mono_null ?_ (ae_iff.1 exA_ae)
  intro x hx h
  apply hx
  rcases h with rfl | h
  · constructor <;> norm_num
  · exact ⟨by linarith [h.1], h.2⟩

lemma exA_mean : ∫ x, x ∂exA = 1 := by
  rw [integral_exA (g := fun x => x) continuous_id]
  simp [integral_id]
  norm_num

/-- **Example A satisfies (`nc:eq:cx`)**: `X - 1 ≤cx -2(X - 1)` for `X ∼ ⅓δ₀ + ⅔U[1, 2]`,
by Jensen's inequality along the complete mix (`0, 1 + V, 2 - V`). -/
theorem exA_cx : CxCond 3 exA 1 := by
  intro φ hφ _ _
  have hc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have e : ∀ x : ℝ, -(((3 : ℕ) : ℝ) - 1) * (x - 1) = -2 * (x - 1) := by
    intro x; push_cast; ring
  simp_rw [e]
  have hL : ∫ x, φ x ∂(exA.map fun x => x - 1) =
      1 / 3 * φ (-1) + 2 / 3 * ∫ x in (1 : ℝ)..2, φ (x - 1) := by
    rw [integral_map (by fun_prop) hc.aestronglyMeasurable,
      integral_exA (g := fun x => φ (x - 1)) (by fun_prop)]
    norm_num
  have hR : ∫ x, φ x ∂(exA.map fun x => -2 * (x - 1)) =
      1 / 3 * φ 2 + 2 / 3 * ∫ x in (1 : ℝ)..2, φ (-2 * (x - 1)) := by
    rw [integral_map (by fun_prop) hc.aestronglyMeasurable,
      integral_exA (g := fun x => φ (-2 * (x - 1))) (by fun_prop)]
    norm_num
  rw [hL, hR]
  have hconv : ∀ a b : ℝ, φ ((a + b) / 2) ≤ (φ a + φ b) / 2 := by
    intro a b
    have := hφ.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    convert this using 2 <;> ring
  have hI : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 1 2 :=
    fun g hg => hg.intervalIntegrable _ _
  set R := ∫ x in (1 : ℝ)..2, φ (-2 * (x - 1)) with hRdef
  have h1 : ∫ x in (1 : ℝ)..2, φ (2 * (x - 1) - 2) = R := by
    have h : ∫ x in (1 : ℝ)..2, φ (2 * ((3 - x) - 1) - 2) =
        ∫ x in (3 - 2 : ℝ)..(3 - 1), φ (2 * (x - 1) - 2) :=
      intervalIntegral.integral_comp_sub_left (fun y => φ (2 * (y - 1) - 2)) 3
    rw [show (3 : ℝ) - 2 = 1 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num] at h
    rw [← h, hRdef]
    congr 1; funext x; congr 1; ring
  have i1 : φ (-1) ≤ R := by
    have : ∫ _ in (1 : ℝ)..2, φ (-1) ≤
        ∫ x in (1 : ℝ)..2, (φ (-2 * (x - 1)) + φ (2 * (x - 1) - 2)) / 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hI _ continuous_const)
        (hI _ (by fun_prop)) fun x _ => ?_
      have := hconv (-2 * (x - 1)) (2 * (x - 1) - 2)
      rwa [show (-2 * (x - 1) + (2 * (x - 1) - 2)) / 2 = -1 by ring] at this
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)), h1,
      ← hRdef] at this
    linarith
  have i2 : ∫ x in (1 : ℝ)..2, φ (x - 1) ≤ (φ 2 + R) / 2 := by
    have : ∫ x in (1 : ℝ)..2, φ (x - 1) ≤
        ∫ x in (1 : ℝ)..2, (φ 2 + φ (2 * (x - 1) - 2)) / 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hI _ (by fun_prop))
        (hI _ (by fun_prop)) fun x _ => ?_
      have := hconv 2 (2 * (x - 1) - 2)
      rwa [show (2 + (2 * (x - 1) - 2)) / 2 = x - 1 by ring] at this
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (hI _ continuous_const) (hI _ (by fun_prop)), h1,
      intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  linarith

/-- At `t = 1`: `(X - 1)₊` does not take finitely many values, so `N((X - 1)₊) = ∞`. -/
lemma exA_normA_pos : normA (exA.map fun x => max (x - 1) 0) = ∞ := by
  rw [normA, if_neg]
  rintro ⟨S, hS⟩
  have hg : Measurable fun x : ℝ => max (x - 1) 0 := by fun_prop
  have hm : MeasurableSet ((fun x : ℝ => max (x - 1) 0) ⁻¹' (↑S)ᶜ) :=
    hg (Finset.measurableSet _).compl
  rw [Measure.map_apply hg (Finset.measurableSet _).compl] at hS
  simp only [exA, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at hS
  have hU : unifI 1 2 ((fun x : ℝ => max (x - 1) 0) ⁻¹' (↑S)ᶜ) = 0 := by
    rcases hS.2 with h | h
    · norm_num at h
    · exact h
  rw [unifI12, Measure.restrict_apply hm] at hU
  have hfin : volume (↑(S.image fun y => y + 1) : Set ℝ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hsub : Icc (1 : ℝ) 2 ⊆ ((fun x : ℝ => max (x - 1) 0) ⁻¹' (↑S)ᶜ ∩ Icc 1 2) ∪
      ↑(S.image fun y => y + 1) := by
    intro x hx
    by_cases hxS : max (x - 1) 0 ∈ (S : Set ℝ)
    · right
      rw [max_eq_left (by linarith [hx.1])] at hxS
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x - 1, hxS, by ring⟩)
    · left; exact ⟨hxS, hx⟩
  have := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [hU, hfin, Real.volume_Icc] at this
  norm_num at this

/-- At `t = 1`, `s = (3 · 1 - 1)/2 = 1`: `(s - X)₊ = (1 - X)₊` takes the values `1` (with
probability `⅓`) and `0`, so `N((X - s)₋) = ⅓`. -/
lemma exA_normA_neg : normA (exA.map fun x => max (1 - x) 0) = ENNReal.ofReal (1 / 3) := by
  have hg : Measurable fun x : ℝ => max (1 - x) 0 := by fun_prop
  have hfc : FinCarried (exA.map fun x => max (1 - x) 0) := by
    refine ⟨{0, 1}, ?_⟩
    rw [Measure.map_apply hg (Finset.measurableSet _).compl]
    refine measure_mono_null ?_ (ae_iff.1 exA_ae)
    intro x hx hx'
    apply hx
    rcases hx' with rfl | hx'
    · norm_num
    · have : max (1 - x) 0 = 0 := max_eq_right (by linarith [hx'.1])
      simp [this]
  have h0 : ∫⁻ x, ‖max (1 - x) 0‖ₑ ∂(volume.restrict (Icc (1 : ℝ) 2)) = 0 := by
    refine (lintegral_eq_zero_iff (by fun_prop)).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp [max_eq_right (by linarith [hx.1] : 1 - x ≤ 0)]
  rw [normA, if_pos hfc, lintegral_map (by fun_prop) hg, exA, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, unifI12, h0]
  norm_num

/-- **The first version's hypothesis is false** (Example A): `F = ⅓δ₀ + ⅔U[1, 2]` is bounded
with mean `1` and satisfies (`nc:eq:cx`) for `n = 3`, but for the norm `normA`, which is in the
first version's class, the first inequality of (`nc:eq:norm`) at `t = 1` reads `∞ ≤ 2 · ⅓`. -/
theorem not_H_shmalo26b_v14 : ¬ H_shmalo26b_v14 := by
  intro H
  have h := (H 3 exA 1 (by norm_num) exA_isProb ⟨2, exA_bdd⟩ (integrable_exA continuous_id)
    exA_mean exA_cx normA normA_isLawNormV14 1).1
  have e : ((((3 : ℕ) : ℝ) * 1 - 1) / (((3 : ℕ) : ℝ) - 1) : ℝ) = 1 := by norm_num
  rw [e, exA_normA_pos, exA_normA_neg] at h
  exact absurd h (not_le.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

/-! ### Remark `nc:rem:classes`: the norm inequalities imply the mean condition -/

/-- If `‖g(X)‖_∞ ≤ m ‖k(X)‖_∞` and `|k(X)| ≤ C` almost surely, then `|g(X)| ≤ m C` almost surely. -/
lemma linf_bound {F : Measure ℝ} {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k) {m C : ℝ}
    (hm : 0 ≤ m) (hC : ∀ᵐ x ∂F, ‖k x‖ ≤ C)
    (h : lpNorm ∞ (F.map g) ≤ ENNReal.ofReal m * lpNorm ∞ (F.map k)) :
    F {x | ENNReal.ofReal (m * C) < ‖g x‖ₑ} = 0 := by
  unfold lpNorm at h
  rw [eLpNorm_map_measure measurable_id.aestronglyMeasurable hg.aemeasurable,
    eLpNorm_map_measure measurable_id.aestronglyMeasurable hk.aemeasurable,
    eLpNorm_exponent_top (measurable_id.comp hg.measurable).aestronglyMeasurable,
    eLpNorm_exponent_top (measurable_id.comp hk.measurable).aestronglyMeasurable] at h
  have hb : eLpNormEssSup (id ∘ k) F ≤ ENNReal.ofReal C := eLpNormEssSup_le_of_ae_bound hC
  have hle : eLpNormEssSup (id ∘ g) F ≤ ENNReal.ofReal (m * C) := by
    rw [ENNReal.ofReal_mul hm]; exact h.trans (mul_le_mul_right hb _)
  refine measure_mono_null ?_ (meas_eLpNormEssSup_lt (f := id ∘ g) (μ := F))
  intro x hx
  exact hle.trans_lt hx

lemma mean_mem_Icc {F : Measure ℝ} [IsProbabilityMeasure F] {a b μ : ℝ}
    (hF : ∀ᵐ x ∂F, x ∈ Icc a b) (hμ : ∫ x, x ∂F = μ) : a ≤ μ ∧ μ ≤ b := by
  have hi : Integrable (fun x : ℝ => x) F := integrable_of_ae_Icc hF continuous_id
  constructor
  · rw [← hμ]
    have := integral_mono_ae (integrable_const a) hi (by filter_upwards [hF] with x hx; exact hx.1)
    simpa using this
  · rw [← hμ]
    have := integral_mono_ae hi (integrable_const b) (by filter_upwards [hF] with x hx; exact hx.2)
    simpa using this

/-- The lower half of the mean condition from the first norm inequality at `t = a` for the `L^∞`
norm; it needs mass near the right end `b`. -/
theorem le_mean_of_normIneqs {n : ℕ} (hn : 2 ≤ n) {F : Measure ℝ} [IsProbabilityMeasure F]
    {a b μ : ℝ} (hF : ∀ᵐ x ∂F, x ∈ Icc a b) (hb : ∀ ε > 0, 0 < F (Ioi (b - ε)))
    (hμ : ∫ x, x ∂F = μ) (h : NormIneqs n F μ) : a + (b - a) / n ≤ μ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have haμ := (mean_mem_Icc hF hμ).1
  by_contra hlt
  push Not at hlt
  set c := (n : ℝ) * (μ - a) with hc
  have hc0 : 0 ≤ c := mul_nonneg hn0.le (by linarith)
  have hcb : c < b - a := by
    have := mul_lt_mul_of_pos_left hlt hn0
    rw [mul_add, mul_div_cancel₀ _ hn0.ne'] at this
    rw [hc]; linarith
  have hs : ((n : ℝ) * μ - a) / (n - 1) = a + c / (n - 1) := by
    rw [hc]; field_simp; ring
  have hk : ∀ᵐ x ∂F, ‖max (((n : ℝ) * μ - a) / (n - 1) - x) 0‖ ≤ c / (n - 1) := by
    filter_upwards [hF] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), hs]
    exact max_le (by linarith [hx.1]) (div_nonneg hc0 hn1.le)
  have hz := linf_bound (F := F) (g := fun x => max (x - a) 0)
    (k := fun x => max (((n : ℝ) * μ - a) / (n - 1) - x) 0) (by fun_prop) (by fun_prop)
    hn1.le hk (h (lpNorm ∞) isLawNorm_linf a).1
  rw [mul_div_cancel₀ _ hn1.ne'] at hz
  have hpos := hb (b - a - c) (by linarith)
  rw [show b - (b - a - c) = a + c by ring] at hpos
  refine hpos.ne' (measure_mono_null (fun x hx => ?_) hz)
  have hx' : a + c < x := hx
  show ENNReal.ofReal c < ‖max (x - a) 0‖ₑ
  rw [Real.eNorm_eq_ofReal_abs, max_eq_left (by linarith), abs_of_nonneg (by linarith)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- The upper half of the mean condition from the second norm inequality at `t = b` for the
`L^∞` norm; it needs mass near the left end `a`. -/
theorem mean_le_of_normIneqs {n : ℕ} (hn : 2 ≤ n) {F : Measure ℝ} [IsProbabilityMeasure F]
    {a b μ : ℝ} (hF : ∀ᵐ x ∂F, x ∈ Icc a b) (ha : ∀ ε > 0, 0 < F (Iio (a + ε)))
    (hμ : ∫ x, x ∂F = μ) (h : NormIneqs n F μ) : μ ≤ b - (b - a) / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hμb := (mean_mem_Icc hF hμ).2
  by_contra hlt
  push Not at hlt
  set c := (n : ℝ) * (b - μ) with hc
  have hc0 : 0 ≤ c := mul_nonneg hn0.le (by linarith)
  have hcb : c < b - a := by
    have := mul_lt_mul_of_pos_left hlt hn0
    rw [mul_sub, mul_div_cancel₀ _ hn0.ne'] at this
    rw [hc]; linarith
  have hs : ((n : ℝ) * μ - b) / (n - 1) = b - c / (n - 1) := by
    rw [hc]; field_simp; ring
  have hk : ∀ᵐ x ∂F, ‖max (x - ((n : ℝ) * μ - b) / (n - 1)) 0‖ ≤ c / (n - 1) := by
    filter_upwards [hF] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), hs]
    exact max_le (by linarith [hx.2]) (div_nonneg hc0 hn1.le)
  have hz := linf_bound (F := F) (g := fun x => max (b - x) 0)
    (k := fun x => max (x - ((n : ℝ) * μ - b) / (n - 1)) 0) (by fun_prop) (by fun_prop)
    hn1.le hk (h (lpNorm ∞) isLawNorm_linf b).2
  rw [mul_div_cancel₀ _ hn1.ne'] at hz
  have hpos := ha (b - c - a) (by linarith)
  rw [show a + (b - c - a) = b - c by ring] at hpos
  refine hpos.ne' (measure_mono_null (fun x hx => ?_) hz)
  have hx' : x < b - c := hx
  show ENNReal.ofReal c < ‖max (b - x) 0‖ₑ
  rw [Real.eNorm_eq_ofReal_abs, max_eq_left (by linarith), abs_of_nonneg (by linarith)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- **Remark `nc:rem:classes`, first claim.** The norm inequalities (`nc:eq:norm`) for all
law-determined norms imply the mean condition (`eq:meancond`), for a law on `[a, b]` whose support
has the ends `a` and `b` and `n ≥ 2`. Only the `L^∞` norm is used, and no hypothesis. -/
theorem meanCond_of_normIneqs {n : ℕ} (hn : 2 ≤ n) {F : Measure ℝ} [IsProbabilityMeasure F]
    {a b μ : ℝ} (hF : ∀ᵐ x ∂F, x ∈ Icc a b) (ha : ∀ ε > 0, 0 < F (Iio (a + ε)))
    (hb : ∀ ε > 0, 0 < F (Ioi (b - ε))) (hμ : ∫ x, x ∂F = μ) (h : NormIneqs n F μ) :
    MeanCond n a b μ :=
  ⟨le_mean_of_normIneqs hn hF hb hμ h, mean_le_of_normIneqs hn hF ha hμ h⟩

/-- **Remark `nc:rem:classes`, second claim, for non-increasing densities.** A non-increasing
density on `(α, β]` (with the hypotheses of Corollary `m:cor:general` except the mean condition)
whose support reaches `β` and which satisfies the norm inequalities (`nc:eq:norm`) is
`n`-completely mixable. The law is carried by `[α, β]` and has the mean `μ` (`hF`, `hμ`, which
restate `hβ` and `hmean` in the form used by `meanCond_of_normIneqs`). -/
theorem completelyMixable_of_normIneqs_mono {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} {α β μ : ℝ}
    (hmono : AntitoneOn f (Ioi α)) (hrc : ∀ x, α < x → ContinuousWithinAt f (Ici x) x)
    (hβ : ∀ x, β ≤ x → f x = 0) (hf1 : ∫⁻ x in Ioi α, ENNReal.ofReal (f x) = 1)
    (hmean : ∫⁻ x in Ioi α, ENNReal.ofReal (x - α) * ENNReal.ofReal (f x) =
      ENNReal.ofReal (μ - α)) (hμα : α < μ)
    (hF : ∀ᵐ x ∂((volume.restrict (Ioi α)).withDensity fun x => ENNReal.ofReal (f x)),
      x ∈ Icc α β)
    (hb : ∀ ε > 0,
      0 < ((volume.restrict (Ioi α)).withDensity fun x => ENNReal.ofReal (f x)) (Ioi (β - ε)))
    (hμ : ∫ x, x ∂((volume.restrict (Ioi α)).withDensity fun x => ENNReal.ofReal (f x)) = μ)
    (h : NormIneqs n ((volume.restrict (Ioi α)).withDensity fun x => ENNReal.ofReal (f x)) μ) :
    ∃ Q : Measure (Fin n → ℝ),
      IsCompleteMix n ((volume.restrict (Ioi α)).withDensity fun x => ENNReal.ofReal (f x)) Q ∧
        ∀ᵐ x ∂Q, ∑ j, x j = n * μ := by
  haveI : IsProbabilityMeasure
      ((volume.restrict (Ioi α)).withDensity fun x => ENNReal.ofReal (f x)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hf1⟩
  exact SlabsMix.cor13_nonincreasing hn hmono hrc hβ hf1 hmean hμα
    (le_mean_of_normIneqs hn hF hb hμ h)

end Mixes.LawNorm
