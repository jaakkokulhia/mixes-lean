import Mixes.Thm113B
import Mixes.BorelSelect

/-!
# Theorem 121 (`mk:thm:large`) completed: maximal entropy and weak continuity

Kernels `k_j(y, ·)` = law of `a_j(y) + M_j(y) V` with `V ∼ q_j`, `(Q_j, q_j) ∈ 𝒢_d(A, L, r, R)`.

* `stepM m s q φ a M`: the conditioned product, on `{y : ∑ y_j = s}` (reference measure `lebT m s`),
  of the laws of the `a_j + M_j V_j`, `V_j` with density `tiltD q_j φ_j`; `stepA_eq`: it is the
  measure of `Mixes.thm121_a` / `Thm113B.thm121_a'`.
* `stepM_entropy`, `stepM_unique`: Proposition 116 for these steps; `thm121_a_entropy`: Theorem
  121 (a) with the claim of maximal entropy.
* `stepM_tendsto`: the steps depend continuously on `(a, M, φ)` (weak convergence);
  `thm121_b_full`: Theorem 121 (b), weak continuity of `x ↦ P(x, ·)` on `𝒯`, a Markov kernel, and an
  invariant law under which every coordinate is stationary.
* `rem124`: Remark 124.

Tychonoff's fixed point theorem stays the hypothesis `Thm113B.TychonoffFP` (through Theorem 113).

Route of the proof of (b), different from the paper's (which writes the map `Φ` of Theorem 113 in
the coordinates of the `Q_j`): the corrections of Theorem 113 are bounded and equi-Lipschitz, so a
subsequence converges pointwise on the `Q_j` (Arzelà–Ascoli, `exists_subseq_lip`); the steps
depend continuously on `(a, M, φ)` (dominated convergence on the fixed hyperplane; the frontiers
of the convex bodies are null, `lebT_frontier_null`, which uses `n ≥ 2`); the limit is a
conditioned-product joint mix of the limit laws, hence the step by uniqueness (`stepM_unique`).
Off `𝒯` the kernel is the point mass at `0`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace Mixes.MarkovLarge

open Mixes.Large

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

section Defs

variable {n : ℕ}

/-- The density of `a_j + M_j V_j`, up to the constant `1 / |det M_j|`, for `V_j` with density
`tiltD q_j φ_j`. -/
def Wd (q φ : Fin n → E → ℝ) (a : Fin n → E) (M : Fin n → E ≃L[ℝ] E) (j : Fin n) (y : E) : ℝ :=
  tiltD (q j) (φ j) ((M j).symm (y - a j))

/-- The conditioned-product step: the conditioned product of the laws of the `a_j + M_j V_j` on
the hyperplane `{y : ∑ y_j = s}`. -/
def stepM (m : ℕ) (s : E) (q φ : Fin (m + 1) → E → ℝ) (a : Fin (m + 1) → E)
    (M : Fin (m + 1) → E ≃L[ℝ] E) : Measure (Fin (m + 1) → E) :=
  condMeas (lebT m s) (Wd q φ a M)

/-- The step as written in `Mixes.thm121_a`: the image under `v ↦ (a_j + M_j v_j)_j` of the
conditioned product of the `tiltD q_j φ_j` on `{v : ∑ M_j v_j = ∑ M_j m_{q_j}}`. -/
def stepA (m : ℕ) (q φ : Fin (m + 1) → E → ℝ) (a : Fin (m + 1) → E)
    (M : Fin (m + 1) → E ≃L[ℝ] E) : Measure (Fin (m + 1) → E) :=
  (condMeas ((lebT m (∑ j, M j (meanD (q j)))).map
    (MeasurableEquiv.piCongrRight fun j => affE (M j).symm 0))
    fun j => tiltD (q j) (φ j)).map fun v j => a j + M j (v j)

end Defs

section Basic

@[simp] lemma piCongrRight_affE_apply {n : ℕ} (L : Fin n → E ≃L[ℝ] E) (t : Fin n → E)
    (v : Fin n → E) (j : Fin n) :
    (MeasurableEquiv.piCongrRight fun j => affE (L j) (t j)) v j = L j (v j) + t j := rfl

/-- Translating every coordinate maps `lebT m c` to `lebT m (c + ∑ t_j)`. -/
lemma lebT_map_add (m : ℕ) (c : E) (t : Fin (m + 1) → E) :
    (lebT m c).map (MeasurableEquiv.piCongrRight fun j =>
      affE (ContinuousLinearEquiv.refl ℝ E) (t j)) = lebT m (c + ∑ j, t j) := by
  have hΨ : Measurable fun (y : Fin m → E) (i : Fin m) => y i + t (Fin.castSucc i) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).add_const _
  rw [lebT, Measure.map_map (MeasurableEquiv.measurable _) (measurable_embedT m c)]
  have hc : (MeasurableEquiv.piCongrRight fun j =>
      affE (ContinuousLinearEquiv.refl ℝ E) (t j)) ∘ embedT m c =
      embedT m (c + ∑ j, t j) ∘ fun y i => y i + t (Fin.castSucc i) := by
    funext y j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Function.comp, piCongrRight_affE_apply, embedT, Fin.snoc_last,
        ContinuousLinearEquiv.refl_apply, Finset.sum_add_distrib]
      rw [Fin.sum_univ_castSucc (f := t)]
      abel
    · simp only [Function.comp, piCongrRight_affE_apply, embedT, Fin.snoc_castSucc,
        ContinuousLinearEquiv.refl_apply]
  rw [hc, ← Measure.map_map (measurable_embedT _ _) hΨ]
  have hpi : (Measure.pi fun _ : Fin m => (volume : Measure E)).map
      (fun y i => y i + t (Fin.castSucc i)) = Measure.pi fun _ : Fin m => (volume : Measure E) := by
    rw [Measure.pi_map_pi (f := fun i => fun z : E => z + t (Fin.castSucc i))
      (fun i => (measurable_add_const _).aemeasurable)]
    simp only [map_add_right_eq_self]
  rw [hpi, lebT]

/-- The step of `Mixes.thm121_a` is `stepM`. -/
lemma stepA_eq (m : ℕ) (q φ : Fin (m + 1) → E → ℝ) (a : Fin (m + 1) → E)
    (M : Fin (m + 1) → E ≃L[ℝ] E) {s : E} (hs : ∑ j, (a j + M j (meanD (q j))) = s) :
    stepA m q φ a M = stepM m s q φ a M := by
  set c := ∑ j, M j (meanD (q j))
  have hF : (fun (v : Fin (m + 1) → E) j => a j + M j (v j)) =
      ⇑(MeasurableEquiv.piCongrRight fun j => affE (M j) (a j)) := by
    funext v j
    simp only [piCongrRight_affE_apply]
    abel
  rw [stepA, hF, condMeas_map, Measure.map_map (MeasurableEquiv.measurable _)
    (MeasurableEquiv.measurable _)]
  have hT : ⇑(MeasurableEquiv.piCongrRight fun j => affE (M j) (a j)) ∘
      ⇑(MeasurableEquiv.piCongrRight fun j => affE (M j).symm 0) =
      ⇑(MeasurableEquiv.piCongrRight fun j => affE (ContinuousLinearEquiv.refl ℝ E) (a j)) := by
    funext v j
    simp
  rw [hT, lebT_map_add]
  have hc : c + ∑ j, a j = s := by
    rw [← hs, Finset.sum_add_distrib, add_comm]
  rw [hc, stepM]
  congr 1
  funext j y
  simp [Wd]

end Basic

section Entropy

variable {n : ℕ}

/-- The entropy `-∫ w log w dλ` of a density `w` with respect to `λ`. -/
def entropyD (lam : Measure (Fin n → E)) (w : (Fin n → E) → ℝ) : ℝ := -∫ x, w x * log (w x) ∂lam

lemma abs_mul_log_le {t : ℝ} (ht : 0 ≤ t) : |t * log t| ≤ t ^ 2 + 1 := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  by_cases h1 : t ≤ 1
  · have := abs_log_mul_self_lt t h h1
    rw [mul_comm]; nlinarith [sq_nonneg t]
  · push Not at h1
    have hl : 0 ≤ log t := log_nonneg h1.le
    have hl2 : log t ≤ t - 1 := log_le_sub_one_of_pos h
    rw [abs_of_nonneg (mul_nonneg ht hl)]
    nlinarith

lemma compl_pi_subset (B : Fin n → Set E) :
    (Set.univ.pi B)ᶜ ⊆ ⋃ i, (fun x : Fin n → E => x i) ⁻¹' (B i)ᶜ := by
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  exact Set.mem_iUnion.2 ⟨i, hi⟩

lemma prod_eq_zero_of_not_mem_pi {hs : Fin n → E → ℝ} {B : Fin n → Set E}
    (hzero : ∀ i, ∀ y ∉ B i, hs i y = 0) {x : Fin n → E} (hx : x ∉ Set.univ.pi B) :
    ∏ i, hs i (x i) = 0 := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i _ hi)

lemma condMeas_eval_compl {lam : Measure (Fin n → E)} {hs : Fin n → E → ℝ} {B : Fin n → Set E}
    (hB : ∀ i, MeasurableSet (B i)) (hzero : ∀ i, ∀ y ∉ B i, hs i y = 0) (i : Fin n) :
    condMeas lam hs ((fun x => x i) ⁻¹' (B i)ᶜ) = 0 := by
  have hmeas : MeasurableSet ((fun x : Fin n → E => x i) ⁻¹' (B i)ᶜ) :=
    measurable_pi_apply i (hB i).compl
  rw [condMeas, withDensity_apply _ hmeas]
  refine (setLIntegral_congr_fun hmeas (g := fun _ => 0) (fun x hx => ?_)).trans (by simp)
  simp only [condProdJ]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hzero i _ hx)]
  simp

/-- A density that vanishes almost everywhere off `S` gives the same measure with respect to
`λ` and to `λ|_S`. -/
lemma withDensity_restrict_of_ae {lam : Measure (Fin n → E)} {S : Set (Fin n → E)}
    (hS : MeasurableSet S) {v : (Fin n → E) → ℝ} (h0 : ∀ᵐ x ∂lam, x ∉ S → v x = 0) :
    (lam.restrict S).withDensity (fun x => ENNReal.ofReal (v x)) =
      lam.withDensity (fun x => ENNReal.ofReal (v x)) := by
  rw [← restrict_withDensity hS]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff, show {x | ¬x ∈ S} = Sᶜ from rfl, withDensity_apply _ hS.compl]
  refine le_antisymm ?_ zero_le
  calc ∫⁻ x in Sᶜ, ENNReal.ofReal (v x) ∂lam = ∫⁻ _x in Sᶜ, 0 ∂lam := by
        refine lintegral_congr_ae ?_
        rw [EventuallyEq, ae_restrict_iff' hS.compl]
        filter_upwards [h0] with x hx hxS
        simp [hx hxS]
    _ ≤ 0 := by simp

/-- Restricting the reference measure to a set off which the product vanishes almost everywhere
does not change the conditioned product. -/
lemma condMeas_restrict (lam : Measure (Fin n → E)) (hs : Fin n → E → ℝ) {S : Set (Fin n → E)}
    (hS : MeasurableSet S) (h0 : ∀ᵐ x ∂lam, x ∉ S → ∏ i, hs i (x i) = 0) :
    condMeas (lam.restrict S) hs = condMeas lam hs := by
  have hZ : ∫ y, ∏ i, hs i (y i) ∂(lam.restrict S) = ∫ y, ∏ i, hs i (y i) ∂lam :=
    setIntegral_eq_integral_of_ae_compl_eq_zero h0
  have hc : condProdJ (lam.restrict S) hs = condProdJ lam hs := by
    funext x; simp only [condProdJ, hZ]
  rw [condMeas, condMeas, hc]
  refine withDensity_restrict_of_ae hS ?_
  filter_upwards [h0] with x hx hxS
  simp [condProdJ, hx hxS]

lemma condProdJ_meas {lam : Measure (Fin n → E)} {hs : Fin n → E → ℝ}
    (hm : ∀ i, Measurable (hs i)) : Measurable (condProdJ lam hs) :=
  (Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)).div_const _

lemma condProdJ_nonneg {lam : Measure (Fin n → E)} {hs : Fin n → E → ℝ}
    (h0 : ∀ i y, 0 ≤ hs i y) (x : Fin n → E) : 0 ≤ condProdJ lam hs x :=
  div_nonneg (Finset.prod_nonneg fun i _ => h0 i _)
    (integral_nonneg fun _ => Finset.prod_nonneg fun i _ => h0 i _)

lemma condProdJ_le {lam : Measure (Fin n → E)} {hs : Fin n → E → ℝ} {b : ℝ}
    (h0 : ∀ i y, 0 ≤ hs i y) (hb : ∀ i y, hs i y ≤ b) (x : Fin n → E) :
    condProdJ lam hs x ≤ b ^ n / ∫ y, ∏ i, hs i (y i) ∂lam := by
  refine div_le_div_of_nonneg_right ?_
    (integral_nonneg fun _ => Finset.prod_nonneg fun i _ => h0 i _)
  calc ∏ i, hs i (x i) ≤ ∏ _i : Fin n, b :=
        Finset.prod_le_prod₀ (fun i _ => h0 i _) fun i _ => hb i _
    _ = b ^ n := by simp

lemma condProdJ_log_integrable (lam : Measure (Fin n → E)) [IsFiniteMeasure lam]
    {hs : Fin n → E → ℝ} (hm : ∀ i, Measurable (hs i)) {b : ℝ}
    (h0 : ∀ i y, 0 ≤ hs i y) (hb : ∀ i y, hs i y ≤ b) :
    Integrable (fun x => condProdJ lam hs x * log (condProdJ lam hs x)) lam := by
  set C := b ^ n / ∫ y, ∏ i, hs i (y i) ∂lam
  refine Integrable.of_bound ((condProdJ_meas hm).mul (condProdJ_meas hm).log).aestronglyMeasurable
    (C ^ 2 + 1) (Eventually.of_forall fun x => ?_)
  have h1 := condProdJ_nonneg (lam := lam) h0 x
  have h2 := condProdJ_le (lam := lam) h0 hb x
  rw [Real.norm_eq_abs]
  refine (abs_mul_log_le h1).trans ?_
  nlinarith

/-- **Proposition 116 for densities on bodies `B_i`** (a reference measure `λ` not concentrated
on `B_1 × ⋯ × B_n`): if `0 < a ≤ h_i ≤ b` on `B_i` and `h_i = 0` off `B_i`, and the conditioned
product `β_h` is a joint mix of `F_1, …, F_n`, then among the joint mixes of `F_1, …, F_n` with a
density `w` with respect to `λ` for which `w log w` is integrable, `β_h` has the largest entropy,
and it is the only maximiser. -/
theorem prop116_vanish (lam : Measure (Fin n → E)) [IsFiniteMeasure lam] {B : Fin n → Set E}
    (hB : ∀ i, MeasurableSet (B i)) {hs : Fin n → E → ℝ} (hm : ∀ i, Measurable (hs i)) {a b : ℝ}
    (ha : 0 < a) (hlo : ∀ i, ∀ y ∈ B i, a ≤ hs i y) (hhi : ∀ i, ∀ y ∈ B i, hs i y ≤ b)
    (hzero : ∀ i, ∀ y ∉ B i, hs i y = 0) (F : Fin n → Measure E)
    (hmix : IsJointMix F (condMeas lam hs))
    (w : (Fin n → E) → ℝ) (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hwmix : IsJointMix F (lam.withDensity fun x => ENNReal.ofReal (w x)))
    (hwlog : Integrable (fun x => w x * log (w x)) lam) :
    entropyD lam w ≤ entropyD lam (condProdJ lam hs) ∧
    (entropyD lam w = entropyD lam (condProdJ lam hs) ↔ w =ᵐ[lam] condProdJ lam hs) := by
  set P := Set.univ.pi B with hPdef
  have hP : MeasurableSet P := MeasurableSet.univ_pi hB
  set lamB := lam.restrict P with hlamB
  have hprod0 : ∀ x, x ∉ P → ∏ i, hs i (x i) = 0 := fun x hx =>
    prod_eq_zero_of_not_mem_pi hzero hx
  have hZ : ∫ y, ∏ i, hs i (y i) ∂lamB = ∫ y, ∏ i, hs i (y i) ∂lam :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hprod0
  have hc : condProdJ lamB hs = condProdJ lam hs := by funext x; simp only [condProdJ, hZ]
  have hc0 : ∀ x, x ∉ P → condProdJ lam hs x = 0 := fun x hx => by
    simp [condProdJ, hprod0 x hx]
  have hFB : ∀ i, F i (B i)ᶜ = 0 := fun i => by
    rw [← hmix.2.2 i, Measure.map_apply (measurable_pi_apply i) (hB i).compl]
    exact condMeas_eval_compl hB hzero i
  have hwP : (lam.withDensity fun x => ENNReal.ofReal (w x)) Pᶜ = 0 := by
    refine measure_mono_null (compl_pi_subset B) (measure_iUnion_null fun i => ?_)
    rw [← Measure.map_apply (measurable_pi_apply i) (hB i).compl, hwmix.2.2 i, hFB i]
  have hw0P : ∀ᵐ x ∂lam, x ∉ P → w x = 0 := by
    rw [withDensity_apply _ hP.compl, lintegral_eq_zero_iff hwm.ennreal_ofReal,
      EventuallyEq, ae_restrict_iff' hP.compl] at hwP
    filter_upwards [hwP] with x hx hxP
    have := hx hxP
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
    exact le_antisymm this (hw0 x)
  have hcm : condMeas lamB hs = condMeas lam hs :=
    condMeas_restrict lam hs hP (Eventually.of_forall fun x hx => hprod0 x hx)
  have hmixB : IsJointMix F
      (lamB.withDensity fun x => ENNReal.ofReal (condProdJ lamB hs x)) := by
    have : (lamB.withDensity fun x => ENNReal.ofReal (condProdJ lamB hs x)) =
        condMeas lamB hs := rfl
    rw [this, hcm]; exact hmix
  have hwmixB : IsJointMix F (lamB.withDensity fun x => ENNReal.ofReal (w x)) := by
    rw [withDensity_restrict_of_ae hP hw0P]; exact hwmix
  have hlamK : ∀ᵐ x ∂lamB, ∀ i, x i ∈ B i :=
    (ae_restrict_mem hP).mono fun x hx i => hx i (Set.mem_univ i)
  have H := prop116 lamB hm ha hlo hhi hlamK F hmixB w hwm hw0 hwmixB hwlog.restrict
  have hI1 : ∫ x, w x * log (w x) ∂lamB = ∫ x, w x * log (w x) ∂lam :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (hw0P.mono fun x hx hxP => by simp [hx hxP])
  have hI2 : ∫ x, condProdJ lam hs x * log (condProdJ lam hs x) ∂lamB =
      ∫ x, condProdJ lam hs x * log (condProdJ lam hs x) ∂lam :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hc0 x hx]
  rw [hc, hI1, hI2] at H
  refine ⟨H.1, ?_⟩
  unfold entropyD
  rw [H.2]
  constructor
  · intro h
    have h' := (ae_restrict_iff' hP).1 h
    filter_upwards [h', hw0P] with x hx1 hx2
    by_cases hx : x ∈ P
    · exact hx1 hx
    · rw [hx2 hx, hc0 x hx]
  · intro h; exact ae_restrict_of_ae h

/-- **Uniqueness of the conditioned-product joint mix** (from Proposition 116): two conditioned
products of densities bounded and bounded below on the same bodies, and zero off them, that are
joint mixes of the same laws, are equal. -/
theorem condMeas_unique (lam : Measure (Fin n → E)) [IsFiniteMeasure lam] {B : Fin n → Set E}
    (hB : ∀ i, MeasurableSet (B i)) {hs hs' : Fin n → E → ℝ} (hm : ∀ i, Measurable (hs i))
    (hm' : ∀ i, Measurable (hs' i)) {a b : ℝ} (ha : 0 < a)
    (hlo : ∀ i, ∀ y ∈ B i, a ≤ hs i y) (hhi : ∀ i, ∀ y ∈ B i, hs i y ≤ b)
    (hlo' : ∀ i, ∀ y ∈ B i, a ≤ hs' i y) (hhi' : ∀ i, ∀ y ∈ B i, hs' i y ≤ b)
    (hzero : ∀ i, ∀ y ∉ B i, hs i y = 0) (hzero' : ∀ i, ∀ y ∉ B i, hs' i y = 0)
    (F : Fin n → Measure E) (hmix : IsJointMix F (condMeas lam hs))
    (hmix' : IsJointMix F (condMeas lam hs')) : condMeas lam hs = condMeas lam hs' := by
  have h0 : ∀ i y, 0 ≤ hs i y := fun i y => by
    by_cases hy : y ∈ B i
    · exact ha.le.trans (hlo i y hy)
    · rw [hzero i y hy]
  have h0' : ∀ i y, 0 ≤ hs' i y := fun i y => by
    by_cases hy : y ∈ B i
    · exact ha.le.trans (hlo' i y hy)
    · rw [hzero' i y hy]
  have hb : ∀ i y, hs i y ≤ max b 0 := fun i y => by
    by_cases hy : y ∈ B i
    · exact (hhi i y hy).trans (le_max_left _ _)
    · rw [hzero i y hy]; exact le_max_right _ _
  have hb' : ∀ i y, hs' i y ≤ max b 0 := fun i y => by
    by_cases hy : y ∈ B i
    · exact (hhi' i y hy).trans (le_max_left _ _)
    · rw [hzero' i y hy]; exact le_max_right _ _
  have H1 := prop116_vanish lam hB hm ha hlo hhi hzero F hmix (condProdJ lam hs')
    (condProdJ_meas hm') (condProdJ_nonneg h0') hmix' (condProdJ_log_integrable lam hm' h0' hb')
  have H2 := prop116_vanish lam hB hm' ha hlo' hhi' hzero' F hmix' (condProdJ lam hs)
    (condProdJ_meas hm) (condProdJ_nonneg h0) hmix (condProdJ_log_integrable lam hm h0 hb)
  have heq := H1.2.1 (le_antisymm H1.1 H2.1)
  rw [condMeas, condMeas]
  exact withDensity_congr_ae (heq.mono fun x hx => by simp only [hx])

end Entropy

section Steps

variable {n : ℕ} {A Lg r R : ℝ}

/-- The body `a_j + M_j Q_j` of the `j`-th step law. -/
def bodyS (Q : Fin n → Set E) (a : Fin n → E) (M : Fin n → E ≃L[ℝ] E) (j : Fin n) : Set E :=
  {y | (M j).symm (y - a j) ∈ Q j}

lemma bodyS_eq_image (Q : Fin n → Set E) (a : Fin n → E) (M : Fin n → E ≃L[ℝ] E) (j : Fin n) :
    bodyS Q a M j = (fun v => M j v + a j) '' Q j := by
  ext y
  constructor
  · intro hy; exact ⟨(M j).symm (y - a j), hy, by simp⟩
  · rintro ⟨v, hv, rfl⟩; simpa [bodyS] using hv

lemma isCompact_bodyS {Q : Fin n → Set E} (hQ : ∀ j, IsCompact (Q j)) (a : Fin n → E)
    (M : Fin n → E ≃L[ℝ] E) (j : Fin n) : IsCompact (bodyS Q a M j) := by
  rw [bodyS_eq_image]; exact (hQ j).image ((M j).continuous.add continuous_const)

lemma measurableSet_bodyS {Q : Fin n → Set E} (hQ : ∀ j, IsCompact (Q j)) (a : Fin n → E)
    (M : Fin n → E ≃L[ℝ] E) (j : Fin n) : MeasurableSet (bodyS Q a M j) :=
  (isCompact_bodyS hQ a M j).isClosed.measurableSet

lemma tiltD_zero {g φ : E → ℝ} {K : Set E} (hz : ∀ y ∉ K, g y = 0) {y : E} (hy : y ∉ K) :
    tiltD g φ y = 0 := by simp [tiltD, hz y hy]

lemma tiltD_congr {g φ φ' : E → ℝ} {K : Set E} (hz : ∀ y ∉ K, g y = 0)
    (h : ∀ y ∈ K, φ y = φ' y) : tiltD g φ = tiltD g φ' := by
  have hp : ∀ y, g y * exp (φ y) = g y * exp (φ' y) := fun y => by
    by_cases hy : y ∈ K
    · rw [h y hy]
    · simp [hz y hy]
  funext y; simp only [tiltD, hp]

lemma tiltD_meas {g φ : E → ℝ} (hg : Measurable g) (hφ : Measurable φ) :
    Measurable (tiltD g φ) :=
  (hg.mul (continuous_exp.measurable.comp hφ)).div_const _

variable {Q : Fin n → Set E} {q φ : Fin n → E → ℝ}

lemma Wd_meas (hG : ∀ j, InG A Lg r R (Q j) (q j)) (hφ : ∀ j, Measurable (φ j))
    (a : Fin n → E) (M : Fin n → E ≃L[ℝ] E) (j : Fin n) : Measurable (Wd q φ a M j) :=
  (tiltD_meas (hG j).meas (hφ j)).comp
    ((M j).symm.continuous.measurable.comp (measurable_id.sub_const _))

lemma Wd_zero (hG : ∀ j, InG A Lg r R (Q j) (q j)) (a : Fin n → E) (M : Fin n → E ≃L[ℝ] E) :
    ∀ j, ∀ y ∉ bodyS Q a M j, Wd q φ a M j y = 0 := fun j _ hy => tiltD_zero (hG j).zero hy

lemma vol_le_ball {K : Set E} {g : E → ℝ} (hr : 0 < r) (hG : InG A Lg r R K g) :
    volume.real K ≤ volume.real (Metric.closedBall (0 : E) R) := by
  obtain ⟨b, hb⟩ := hG.ball
  have hbK : b ∈ K := hb (Metric.mem_closedBall_self hr.le)
  have hsub : K ⊆ Metric.closedBall b R := fun y hy => hG.diam y hy b hbK
  rw [measureReal_def, measureReal_def, ← Measure.addHaar_closedBall_center volume b]
  exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hsub)

lemma ball_vol_pos {K : Set E} {g : E → ℝ} (hr : 0 < r) (hG : InG A Lg r R K g) :
    0 < volume.real (Metric.closedBall (0 : E) R) :=
  lt_of_lt_of_le hG.volPos (vol_le_ball hr hG)

/-- Bounds for the step densities: `0 < e^{-(A+2B)} / |B_R| ≤ W_j` on the body, `W_j ≤
e^{A+2B} / |B_r|` everywhere, and `W_j ≥ 0`. -/
lemma Wd_bounds (hr : 0 < r) (hG : ∀ j, InG A Lg r R (Q j) (q j)) (hφm : ∀ j, Measurable (φ j))
    {B : ℝ} (hφB : ∀ j, ∀ v ∈ Q j, |φ j v| ≤ B) (a : Fin n → E) (M : Fin n → E ≃L[ℝ] E) :
    (∀ j, ∀ y ∈ bodyS Q a M j,
      exp (-(A + 2 * B)) / volume.real (Metric.closedBall (0 : E) R) ≤ Wd q φ a M j y) ∧
    (∀ j y, Wd q φ a M j y ≤ exp (A + 2 * B) / volume.real (Metric.closedBall (0 : E) r)) ∧
    (∀ j y, 0 ≤ Wd q φ a M j y) := by
  have hH := fun j => Thm113B.ig_tilt_GH (hG j) (hφm j) (hφB j)
  refine ⟨fun j y hy => ?_, fun j y => (hH j).le hr _, fun j y => (hH j).nonneg hr _⟩
  have h1 := (hH j).low _ hy
  have h2 := vol_le_ball hr (hG j)
  have h3 := (hH j).nonneg hr ((M j).symm (y - a j))
  rw [Wd, div_le_iff₀ (ball_vol_pos hr (hG j))]
  calc exp (-(A + 2 * B)) ≤ volume.real (Q j) * tiltD (q j) (φ j) ((M j).symm (y - a j)) := h1
    _ ≤ volume.real (Metric.closedBall (0 : E) R) * tiltD (q j) (φ j) ((M j).symm (y - a j)) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = _ := mul_comm _ _

lemma lebT_pi_lt_top (m : ℕ) (s : E) {C : Fin (m + 1) → Set E} (hC : ∀ j, MeasurableSet (C j))
    (hfin : ∀ j, volume (C j) < ⊤) : lebT m s (Set.univ.pi C) < ⊤ := by
  rw [lebT, Measure.map_apply (measurable_embedT m s) (MeasurableSet.univ_pi hC)]
  calc _ ≤ (Measure.pi fun _ : Fin m => (volume : Measure E))
        (Set.univ.pi fun i => C (Fin.castSucc i)) := by
        refine measure_mono fun y hy i _ => ?_
        have := hy (Fin.castSucc i) (Set.mem_univ _)
        simpa [embedT] using this
    _ < ⊤ := by
        rw [Measure.pi_pi]; exact ENNReal.prod_lt_top fun i _ => hfin _

/-- **Uniqueness of the conditioned-product step** (Proposition 116): two steps with bounded
measurable corrections that are joint mixes of the same laws are equal. -/
theorem stepM_unique {m : ℕ} {B : ℝ} (hr : 0 < r) {Q : Fin (m + 1) → Set E}
    {q : Fin (m + 1) → E → ℝ} (hG : ∀ j, InG A Lg r R (Q j) (q j)) {φ φ' : Fin (m + 1) → E → ℝ}
    (hφm : ∀ j, Measurable (φ j)) (hφB : ∀ j, ∀ v ∈ Q j, |φ j v| ≤ B)
    (hφm' : ∀ j, Measurable (φ' j)) (hφB' : ∀ j, ∀ v ∈ Q j, |φ' j v| ≤ B)
    (a : Fin (m + 1) → E) (M : Fin (m + 1) → E ≃L[ℝ] E) (s : E) (F : Fin (m + 1) → Measure E)
    (hmix : IsJointMix F (stepM m s q φ a M)) (hmix' : IsJointMix F (stepM m s q φ' a M)) :
    stepM m s q φ a M = stepM m s q φ' a M := by
  have hQ : ∀ j, IsCompact (Q j) := fun j => (hG j).compact
  have hBm : ∀ j, MeasurableSet (bodyS Q a M j) := measurableSet_bodyS hQ a M
  set P := Set.univ.pi (bodyS Q a M)
  have hP : MeasurableSet P := MeasurableSet.univ_pi hBm
  have hfin : lebT m s P < ⊤ :=
    lebT_pi_lt_top m s hBm fun j => (isCompact_bodyS hQ a M j).measure_lt_top
  have : IsFiniteMeasure ((lebT m s).restrict P) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hr1 := condMeas_restrict (lebT m s) (Wd q φ a M) hP
    (Eventually.of_forall fun x hx => prod_eq_zero_of_not_mem_pi (Wd_zero hG a M) hx)
  have hr2 := condMeas_restrict (lebT m s) (Wd q φ' a M) hP
    (Eventually.of_forall fun x hx => prod_eq_zero_of_not_mem_pi (Wd_zero hG a M) hx)
  obtain ⟨hlo, hhi, -⟩ := Wd_bounds hr hG hφm hφB a M
  obtain ⟨hlo', hhi', -⟩ := Wd_bounds hr hG hφm' hφB' a M
  unfold stepM at hmix hmix' ⊢
  rw [← hr1] at hmix ⊢
  rw [← hr2] at hmix' ⊢
  exact condMeas_unique _ hBm (Wd_meas hG hφm a M) (Wd_meas hG hφm' a M)
    (div_pos (exp_pos _) (ball_vol_pos hr (hG 0))) hlo (fun j y _ => hhi j y) hlo'
    (fun j y _ => hhi' j y) (Wd_zero hG a M) (Wd_zero hG a M) F hmix hmix'

/-- **Proposition 116 for the steps**: with respect to the Lebesgue measure `λ_T` of the
hyperplane `{∑ y_j = s}` restricted to a set `T` of finite measure that contains the tuples of the
bodies with sum `s` (for instance `T = 𝒯(K; s)`), the step has the density `condProdJ λ_T W`, and
it is the unique joint mix of maximal entropy among the joint mixes of the same laws with a
density `w` for which `w log w` is integrable. -/
theorem stepM_entropy {m : ℕ} {B : ℝ} (hr : 0 < r) {Q : Fin (m + 1) → Set E}
    {q : Fin (m + 1) → E → ℝ} (hG : ∀ j, InG A Lg r R (Q j) (q j)) {φ : Fin (m + 1) → E → ℝ}
    (hφm : ∀ j, Measurable (φ j)) (hφB : ∀ j, ∀ v ∈ Q j, |φ j v| ≤ B)
    (a : Fin (m + 1) → E) (M : Fin (m + 1) → E ≃L[ℝ] E) (s : E)
    {T : Set (Fin (m + 1) → E)} (hTm : MeasurableSet T) (hTfin : lebT m s T < ⊤)
    (hT : ∀ y : Fin (m + 1) → E, (∀ j, y j ∈ bodyS Q a M j) → ∑ j, y j = s → y ∈ T)
    (F : Fin (m + 1) → Measure E) (hmix : IsJointMix F (stepM m s q φ a M)) :
    stepM m s q φ a M = ((lebT m s).restrict T).withDensity
      (fun y => ENNReal.ofReal (condProdJ ((lebT m s).restrict T) (Wd q φ a M) y)) ∧
    ∀ w : (Fin (m + 1) → E) → ℝ, Measurable w → (∀ y, 0 ≤ w y) →
      IsJointMix F (((lebT m s).restrict T).withDensity fun y => ENNReal.ofReal (w y)) →
      Integrable (fun y => w y * log (w y)) ((lebT m s).restrict T) →
      entropyD ((lebT m s).restrict T) w ≤
        entropyD ((lebT m s).restrict T) (condProdJ ((lebT m s).restrict T) (Wd q φ a M)) ∧
      (entropyD ((lebT m s).restrict T) w =
        entropyD ((lebT m s).restrict T) (condProdJ ((lebT m s).restrict T) (Wd q φ a M)) ↔
        w =ᵐ[(lebT m s).restrict T] condProdJ ((lebT m s).restrict T) (Wd q φ a M)) := by
  have hQ : ∀ j, IsCompact (Q j) := fun j => (hG j).compact
  have hBm : ∀ j, MeasurableSet (bodyS Q a M j) := measurableSet_bodyS hQ a M
  have h0 : ∀ᵐ x ∂(lebT m s), x ∉ T → ∏ i, Wd q φ a M i (x i) = 0 := by
    filter_upwards [ae_sum_lebT m s] with x hx hxT
    by_contra hne
    refine hxT (hT x (fun j => ?_) hx)
    by_contra hj
    exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (Wd_zero hG a M j _ hj))
  have hres : condMeas ((lebT m s).restrict T) (Wd q φ a M) = stepM m s q φ a M :=
    condMeas_restrict _ _ hTm h0
  have : IsFiniteMeasure ((lebT m s).restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hTfin⟩
  obtain ⟨hlo, hhi, -⟩ := Wd_bounds hr hG hφm hφB a M
  refine ⟨hres.symm, fun w hwm hw0 hwmix hwlog => ?_⟩
  exact prop116_vanish _ hBm (Wd_meas hG hφm a M) (div_pos (exp_pos _) (ball_vol_pos hr (hG 0)))
    hlo (fun j y _ => hhi j y) (Wd_zero hG a M) F (by rw [hres]; exact hmix) w hwm hw0 hwmix
    hwlog

end Steps

section Thm121a

/-- Steps from Theorem 113: for `n ≥ N`, laws `a_j + M_j V`, `V ∼ q_j`, with `‖M_j‖, ‖M_j⁻¹‖ ≤ κ`
have a conditioned-product joint mix `stepM` (sum `s = ∑ (a_j + M_j m_{q_j})`) with measurable
corrections `φ_j`, zero off `Q_j`, with `sup_{Q_j} |φ_j| ≤ ε_n` and `sup + Lip ≤ κ ε_n` on `Q_j`. -/
theorem exists_step (h113 : Thm113 E) {A Lg r R κ : ℝ} (hA : 0 ≤ A) (hLg : 0 ≤ Lg) (hr : 0 < r)
    (hrR : r ≤ R) (hκ : 1 ≤ κ) :
    ∃ N : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ m : ℕ, N ≤ m + 1 → ∀ (Q : Fin (m + 1) → Set E) (q : Fin (m + 1) → E → ℝ),
      (∀ j, InG A Lg r R (Q j) (q j)) → ∀ (a : Fin (m + 1) → E) (M : Fin (m + 1) → E ≃L[ℝ] E),
      (∀ j, ‖(M j : E →L[ℝ] E)‖ ≤ κ) → (∀ j, ‖((M j).symm : E →L[ℝ] E)‖ ≤ κ) →
      ∃ φ : Fin (m + 1) → E → ℝ, (∀ j, Measurable (φ j)) ∧ (∀ j, ∀ v ∉ Q j, φ j v = 0) ∧
        (∀ j, ∀ v ∈ Q j, |φ j v| ≤ ε (m + 1)) ∧ (∀ j, SupLipLE (Q j) (φ j) (κ * ε (m + 1))) ∧
        IsJointMix (fun j => affLaw (q j) (a j) (M j))
          (stepM m (∑ j, (a j + M j (meanD (q j)))) q φ a M) := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨N, ε, hε, H⟩ := h113 A (κ * Lg) (r / κ) (κ * R) hA (by positivity) (by positivity)
    (by
      calc r / κ ≤ r := div_le_self hr.le hκ
        _ ≤ R := hrR
        _ ≤ κ * R := le_mul_of_one_le_left (hr.le.trans hrR) hκ)
  refine ⟨N, ε, hε, fun m hm Q q hG a M hM hMi => ?_⟩
  set K' : Fin (m + 1) → Set E := fun j => affE (M j) 0 '' Q j
  set g' : Fin (m + 1) → E → ℝ := fun j => pushD (M j) 0 (q j)
  have hG' : ∀ j, InG A (κ * Lg) (r / κ) (κ * R) (K' j) (g' j) := by
    intro j
    refine (hG j).push hLg (M j) 0 ?_ ?_ ?_
    · obtain ⟨b, hb⟩ := (hG j).ball
      refine ⟨M j b, fun z hz => ⟨(M j).symm z, hb ?_, by simp⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      have : (M j).symm z - b = (M j).symm (z - M j b) := by simp
      rw [this]
      calc ‖(M j).symm (z - M j b)‖ ≤ ‖((M j).symm : E →L[ℝ] E)‖ * ‖z - M j b‖ :=
            ((M j).symm : E →L[ℝ] E).le_opNorm _
        _ ≤ κ * (r / κ) := mul_le_mul (hMi j) hz (norm_nonneg _) hκ0.le
        _ = r := by field_simp
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [affE_apply, add_zero, dist_eq_norm, ← map_sub]
      calc ‖M j (x - y)‖ ≤ ‖(M j : E →L[ℝ] E)‖ * ‖x - y‖ := (M j : E →L[ℝ] E).le_opNorm _
        _ ≤ κ * R := mul_le_mul (hM j) (by rw [← dist_eq_norm]; exact (hG j).diam x hx y hy)
            (norm_nonneg _) hκ0.le
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMi j) hLg
  obtain ⟨φ', -, hφb, hmix, -⟩ := H m hm K' g' hG'
  have hs : ∑ j, meanD (g' j) = ∑ j, M j (meanD (q j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [meanD_pushD (hG j), add_zero]
  rw [hs] at hmix
  classical
  set φ : Fin (m + 1) → E → ℝ := fun j => (Q j).piecewise (fun v => φ' j (M j v)) 0 with hφdef
  have hMK : ∀ j, ∀ v ∈ Q j, M j v ∈ K' j := fun j v hv => ⟨v, hv, by simp⟩
  have hφQ : ∀ j, ∀ v ∈ Q j, φ j v = φ' j (M j v) := fun j v hv =>
    Set.piecewise_eq_of_mem _ _ _ hv
  have hφQc : ∀ j, ∀ v ∉ Q j, φ j v = 0 := fun j v hv => Set.piecewise_eq_of_notMem _ _ _ hv
  have hbd : ∀ j, ∃ S Lc : ℝ, 0 ≤ S ∧ 0 ≤ Lc ∧ (∀ v ∈ Q j, |φ j v| ≤ S) ∧
      (∀ v ∈ Q j, ∀ w ∈ Q j, |φ j v - φ j w| ≤ κ * Lc * dist v w) ∧ S + Lc ≤ ε (m + 1) := by
    intro j
    obtain ⟨S, Lc, hS0, hL0, hS, hL, hSL⟩ := hφb j
    refine ⟨S, Lc, hS0, hL0, fun v hv => ?_, fun v hv w hw => ?_, hSL⟩
    · rw [hφQ j v hv]; exact hS _ (hMK j v hv)
    · rw [hφQ j v hv, hφQ j w hw]
      refine (hL _ (hMK j v hv) _ (hMK j w hw)).trans ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      calc Lc * ‖M j (v - w)‖ ≤ Lc * (κ * ‖v - w‖) :=
            mul_le_mul_of_nonneg_left (((M j : E →L[ℝ] E).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _))) hL0
        _ = κ * Lc * ‖v - w‖ := by ring
  have hcont : ∀ j, ContinuousOn (fun v => φ' j (M j v)) (Q j) := by
    intro j
    obtain ⟨S, Lc, -, hL0, -, hL, -⟩ := hφb j
    have hc' : ContinuousOn (φ' j) (K' j) := by
      refine fun y hy => Metric.continuousWithinAt_iff.2 fun e he =>
        ⟨e / (Lc + 1), by positivity, fun {z} hz hzy => ?_⟩
      rw [Real.dist_eq]
      calc |φ' j z - φ' j y| ≤ Lc * dist z y := hL z hz y hy
        _ ≤ Lc * (e / (Lc + 1)) := mul_le_mul_of_nonneg_left hzy.le hL0
        _ < e := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    exact hc'.comp (M j).continuous.continuousOn (fun v hv => hMK j v hv)
  have hφm : ∀ j, Measurable (φ j) := fun j =>
    (hcont j).measurable_piecewise continuousOn_const (hG j).compact.isClosed.measurableSet
  refine ⟨φ, hφm, hφQc, fun j v hv => ?_, fun j => ?_, ?_⟩
  · obtain ⟨S, Lc, -, hL0, hS, -, hSL⟩ := hbd j
    exact (hS v hv).trans (by linarith)
  · obtain ⟨S, Lc, hS0, hL0, hS, hL, hSL⟩ := hbd j
    refine ⟨S, κ * Lc, hS0, by positivity, hS, hL, ?_⟩
    have h1 : S ≤ κ * S := le_mul_of_one_le_left hS0 hκ
    have h2 : κ * (S + Lc) ≤ κ * ε (m + 1) := mul_le_mul_of_nonneg_left hSL hκ0.le
    linarith
  · set c0 := ∑ j, M j (meanD (q j))
    set T := MeasurableEquiv.piCongrRight fun j =>
      affE (ContinuousLinearEquiv.refl ℝ E) (a j) with hT
    have hdens : (fun j y => tiltD (g' j) (φ' j)
        ((affE (ContinuousLinearEquiv.refl ℝ E) (a j)).symm y)) =
        fun j y => (jac (M j))⁻¹ * Wd q φ a M j y := by
      funext j y
      have h1 := tiltD_pushD (M j) (q j) (φ' j) ((M j).symm (y - a j))
      rw [ContinuousLinearEquiv.apply_symm_apply] at h1
      simp only [affE_symm_apply, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.refl_apply, g', Wd]
      rw [h1, tiltD_congr (hG j).zero (fun v hv => (hφQ j v hv).symm)]
    have hsum : ∑ j, (a j + M j (meanD (q j))) = c0 + ∑ j, a j := by
      rw [Finset.sum_add_distrib, add_comm]
    have hstep : stepM m (∑ j, (a j + M j (meanD (q j)))) q φ a M =
        (condMeas (lebT m c0) fun j => tiltD (g' j) (φ' j)).map T := by
      rw [condMeas_map, lebT_map_add, hdens,
        condMeas_smul _ _ _ (fun j => inv_ne_zero (jac_pos (M j)).ne'), hsum]
      rfl
    have hprob : IsProbabilityMeasure (condMeas (lebT m c0) fun j => tiltD (g' j) (φ' j)) :=
      hmix.1
    rw [hstep]
    refine ⟨inferInstance, ?_, fun j => ?_⟩
    · obtain ⟨s', hs'⟩ := hmix.2.1
      refine ⟨s' + ∑ j, a j, ?_⟩
      rw [ae_map_iff T.measurable.aemeasurable
        (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j)
          continuous_const).measurableSet]
      filter_upwards [hs'] with x hx
      simp only [hT, piCongrRight_affE_apply, ContinuousLinearEquiv.refl_apply,
        Finset.sum_add_distrib, hx]
    · rw [Measure.map_map (measurable_pi_apply j) T.measurable]
      have : (fun x : Fin (m + 1) → E => x j) ∘ T =
          affE (ContinuousLinearEquiv.refl ℝ E) (a j) ∘ fun x => x j := rfl
      rw [this, ← Measure.map_map (affE _ _).measurable (measurable_pi_apply j), hmix.2.2 j]
      show Measure.map _ (densMeas (g' j)) = affLaw (q j) (a j) (M j)
      rw [show densMeas (g' j) = (densMeas (q j)).map (affE (M j) 0) from (densMeas_map _ _).symm,
        Measure.map_map (affE _ _).measurable (affE _ _).measurable, affLaw]
      congr 1
      funext v
      simp only [Function.comp, affE_apply, ContinuousLinearEquiv.refl_apply, add_zero]
      abel

lemma sum_step_eq {m : ℕ} {K : Fin (m + 1) → Set E} {q : Fin (m + 1) → E → ℝ}
    {a : Fin (m + 1) → E → E} {M : Fin (m + 1) → E → E ≃L[ℝ] E}
    {Γ : E →L[ℝ] E} {c : Fin (m + 1) → E} {s : E}
    (hmean : ∀ j, ∀ y ∈ K j, a j y + M j y (meanD (q j)) = Γ y + c j) (hs : Γ s + ∑ j, c j = s)
    {x : Fin (m + 1) → E} (hx : x ∈ tset K s) :
    ∑ j, (a j (x j) + M j (x j) (meanD (q j))) = s := by
  rw [Finset.sum_congr rfl fun j _ => hmean j _ (hx.1 j (Set.mem_univ _)),
    Finset.sum_add_distrib, ← map_sum, hx.2, hs]

lemma tset_meas {m : ℕ} {K : Fin (m + 1) → Set E} (hK : ∀ j, IsCompact (K j)) (s : E) :
    MeasurableSet (tset K s) :=
  (isCompact_tset hK s).isClosed.measurableSet

lemma lebT_tset_lt_top {m : ℕ} {K : Fin (m + 1) → Set E} (hK : ∀ j, IsCompact (K j)) (s : E) :
    lebT m s (tset K s) < ⊤ :=
  (measure_mono Set.inter_subset_left).trans_lt
    (lebT_pi_lt_top m s (fun j => (hK j).isClosed.measurableSet) fun j => (hK j).measure_lt_top)

/-- **Theorem 121 (a)** (`mk:thm:large`) with the claim of maximal entropy, given Tychonoff's fixed
point theorem. For `n = m + 1 ≥ N` and `x ∈ 𝒯(K; s)` there are measurable corrections `φ_j` with
`sup_{Q_j} |φ_j| ≤ ε_n` (and `sup + Lip ≤ κ ε_n` on `Q_j`) such that the step `P(x, ·)` of
`Thm113B.thm121_a'` (`stepA`: the law of `(a_j(x_j) + M_j(x_j) V_j)_j`, `V` the conditioned product
of the `q_j e^{φ_j} / ∫ q_j e^{φ_j}` on `∑ M_j(x_j) V_j = s - ∑ a_j(x_j)`) is a joint mix of the
`k_j(x_j, ·)` concentrated on `𝒯`; it has the density `w_h = condProdJ λ W` with respect to the
Lebesgue measure `λ` of `𝒯` (`(lebT m s).restrict 𝒯`), and `w_h` is the unique maximiser of the
entropy `-∫ w log w dλ` among the densities `w` of joint mixes of the `k_j(x_j, ·)` for which
`w log w` is integrable. -/
theorem thm121_a_entropy (hS : Thm113B.TychonoffFP.{u}) {A Lg r R κ : ℝ} (hA : 0 ≤ A)
    (hLg : 0 ≤ Lg) (hr : 0 < r) (hrR : r ≤ R) (hκ : 1 ≤ κ) :
    ∃ N : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ m : ℕ, N ≤ m + 1 → ∀ (Q : Fin (m + 1) → Set E) (q : Fin (m + 1) → E → ℝ),
      (∀ j, InG A Lg r R (Q j) (q j)) →
      ∀ (K : Fin (m + 1) → Set E), (∀ j, IsCompact (K j)) → ∀ (a : Fin (m + 1) → E → E)
        (M : Fin (m + 1) → E → E ≃L[ℝ] E) (Γ : E →L[ℝ] E) (c : Fin (m + 1) → E) (s : E),
      (∀ j y, ‖(M j y : E →L[ℝ] E)‖ ≤ κ) → (∀ j y, ‖((M j y).symm : E →L[ℝ] E)‖ ≤ κ) →
      (∀ j, ∀ y ∈ K j, ∀ v ∈ Q j, a j y + M j y v ∈ K j) →
      (∀ j, ∀ y ∈ K j, a j y + M j y (meanD (q j)) = Γ y + c j) → Γ s + ∑ j, c j = s →
      ∀ x ∈ tset K s, ∃ φ : Fin (m + 1) → E → ℝ, (∀ j, Measurable (φ j)) ∧
        (∀ j, ∀ v ∈ Q j, |φ j v| ≤ ε (m + 1)) ∧ (∀ j, SupLipLE (Q j) (φ j) (κ * ε (m + 1))) ∧
        IsJointMix (fun j => affLaw (q j) (a j (x j)) (M j (x j)))
          (stepA m q φ (fun j => a j (x j)) (fun j => M j (x j))) ∧
        stepA m q φ (fun j => a j (x j)) (fun j => M j (x j)) (tset K s)ᶜ = 0 ∧
        stepA m q φ (fun j => a j (x j)) (fun j => M j (x j)) =
          ((lebT m s).restrict (tset K s)).withDensity (fun y => ENNReal.ofReal
            (condProdJ ((lebT m s).restrict (tset K s))
              (Wd q φ (fun j => a j (x j)) (fun j => M j (x j))) y)) ∧
        ∀ w : (Fin (m + 1) → E) → ℝ, Measurable w → (∀ y, 0 ≤ w y) →
          IsJointMix (fun j => affLaw (q j) (a j (x j)) (M j (x j)))
            (((lebT m s).restrict (tset K s)).withDensity fun y => ENNReal.ofReal (w y)) →
          Integrable (fun y => w y * log (w y)) ((lebT m s).restrict (tset K s)) →
          entropyD ((lebT m s).restrict (tset K s)) w ≤
            entropyD ((lebT m s).restrict (tset K s)) (condProdJ ((lebT m s).restrict (tset K s))
              (Wd q φ (fun j => a j (x j)) (fun j => M j (x j)))) ∧
          (entropyD ((lebT m s).restrict (tset K s)) w =
            entropyD ((lebT m s).restrict (tset K s)) (condProdJ ((lebT m s).restrict (tset K s))
              (Wd q φ (fun j => a j (x j)) (fun j => M j (x j)))) ↔
            w =ᵐ[(lebT m s).restrict (tset K s)] condProdJ ((lebT m s).restrict (tset K s))
              (Wd q φ (fun j => a j (x j)) (fun j => M j (x j)))) := by
  obtain ⟨N, ε, hε, H⟩ := exists_step (E := E) (Thm113B.thm113 hS) hA hLg hr hrR hκ
  refine ⟨N, ε, hε, fun m hm Q q hG K hK a M Γ c s hM hMi haK hmean hs x hx => ?_⟩
  obtain ⟨φ, hφm, -, hφB, hφL, hmix⟩ := H m hm Q q hG (fun j => a j (x j))
    (fun j => M j (x j)) (fun j => hM j _) (fun j => hMi j _)
  have hsum := sum_step_eq hmean hs hx
  rw [hsum] at hmix
  have hA' := stepA_eq m q φ (fun j => a j (x j)) (fun j => M j (x j)) hsum
  have hT : ∀ y : Fin (m + 1) → E, (∀ j, y j ∈ bodyS Q (fun j => a j (x j))
      (fun j => M j (x j)) j) → ∑ j, y j = s → y ∈ tset K s := by
    intro y hy hys
    refine ⟨fun j _ => ?_, hys⟩
    have := haK j _ (hx.1 j (Set.mem_univ _)) _ (hy j)
    simpa using this
  obtain ⟨hdens, hent⟩ := stepM_entropy hr hG hφm hφB _ _ s (tset_meas hK s)
    (lebT_tset_lt_top hK s) hT _ hmix
  refine ⟨φ, hφm, hφB, hφL, by rw [hA']; exact hmix, ?_, by rw [hA']; exact hdens, hent⟩
  rw [hA', hdens, withDensity_apply _ (tset_meas hK s).compl,
    Measure.restrict_restrict (tset_meas hK s).compl]
  simp

end Thm121a

section Continuity

variable {A Lg r R : ℝ}

lemma continuousOn_of_lip {K : Set E} {f : E → ℝ} {L : ℝ}
    (h : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ L * dist x y) : ContinuousOn f K := by
  refine fun y hy => Metric.continuousWithinAt_iff.2 fun e he =>
    ⟨e / (|L| + 1), by positivity, fun {z} hz hzy => ?_⟩
  rw [Real.dist_eq]
  calc |f z - f y| ≤ L * dist z y := h z hz y hy
    _ ≤ |L| * dist z y := mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg
    _ ≤ |L| * (e / (|L| + 1)) := mul_le_mul_of_nonneg_left hzy.le (abs_nonneg L)
    _ < e := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg L]

lemma ing_continuousOn {K : Set E} {g : E → ℝ} (hG : InG A Lg r R K g) : ContinuousOn g K := by
  have h1 : ContinuousOn (fun y => log (g y)) K := continuousOn_of_lip hG.lip
  refine (continuous_exp.comp_continuousOn h1).congr fun y hy => ?_
  simp [Function.comp, exp_log (hG.gpos hy)]

/-- If `M_i → M` in operator norm, with `‖M_i⁻¹‖ ≤ κ`, and `z_i → z`, then `M_i⁻¹ z_i → M⁻¹ z`. -/
lemma symm_tendsto {Ms : ℕ → E ≃L[ℝ] E} {M : E ≃L[ℝ] E} {κ : ℝ}
    (hMs : Tendsto (fun i => (Ms i : E →L[ℝ] E)) atTop (𝓝 (M : E →L[ℝ] E)))
    (hMi : ∀ i, ‖((Ms i).symm : E →L[ℝ] E)‖ ≤ κ) {zs : ℕ → E} {z : E}
    (hz : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun i => (Ms i).symm (zs i)) atTop (𝓝 (M.symm z)) := by
  have h1 : Tendsto (fun i => zs i - Ms i (M.symm z)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => (Ms i : E →L[ℝ] E) (M.symm z)) atTop
        (𝓝 ((M : E →L[ℝ] E) (M.symm z))) :=
      ((ContinuousLinearMap.apply ℝ E (M.symm z)).continuous.tendsto _).comp hMs
    have h3 := hz.sub h2
    simpa using h3
  have h3 : ∀ i, (Ms i).symm (zs i) - M.symm z = (Ms i).symm (zs i - Ms i (M.symm z)) :=
    fun i => by rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) (by simpa using h1.norm.const_mul κ)
  rw [h3 i]
  calc ‖(Ms i).symm (zs i - Ms i (M.symm z))‖ ≤
        ‖((Ms i).symm : E →L[ℝ] E)‖ * ‖zs i - Ms i (M.symm z)‖ :=
        ((Ms i).symm : E →L[ℝ] E).le_opNorm _
    _ ≤ κ * ‖zs i - Ms i (M.symm z)‖ := mul_le_mul_of_nonneg_right (hMi i) (norm_nonneg _)

/-- Pointwise convergence of tilted densities at a point off the frontier of the body. -/
lemma tilt_tendsto {K : Set E} {g : E → ℝ} (hG : InG A Lg r R K g) {φs : ℕ → E → ℝ}
    {φ : E → ℝ} (hφm : ∀ i, Measurable (φs i)) (hφ : Measurable φ) {B Lc : ℝ}
    (hB : ∀ i, ∀ v ∈ K, |φs i v| ≤ B) (hB' : ∀ v ∈ K, |φ v| ≤ B)
    (hL : ∀ i, ∀ v ∈ K, ∀ w ∈ K, |φs i v - φs i w| ≤ Lc * dist v w)
    (hlim : ∀ v ∈ K, Tendsto (fun i => φs i v) atTop (𝓝 (φ v)))
    {ws : ℕ → E} {w : E} (hw : Tendsto ws atTop (𝓝 w)) (hwf : w ∉ frontier K) :
    Tendsto (fun i => tiltD g (φs i) (ws i)) atTop (𝓝 (tiltD g φ w)) := by
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    by_cases hy : y ∈ K
    · exact (hG.gpos hy).le
    · rw [hG.zero y hy]
  -- the normalising constants converge
  have hZ : Tendsto (fun i => ∫ z, g z * exp (φs i z)) atTop (𝓝 (∫ z, g z * exp (φ z))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => g z * exp B)
      (Eventually.of_forall fun i =>
        (hG.meas.mul (continuous_exp.measurable.comp (hφm i))).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => ?_)
      (hG.integrable.mul_const _) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 z) (exp_pos _).le)]
      by_cases hz : z ∈ K
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (abs_le.1 (hB i z hz)).2) (hg0 z)
      · simp [hG.zero z hz]
    · by_cases hz : z ∈ K
      · exact tendsto_const_nhds.mul ((continuous_exp.tendsto _).comp (hlim z hz))
      · simp only [hG.zero z hz, zero_mul]; exact tendsto_const_nhds
  have hZpos : 0 < ∫ z, g z * exp (φ z) :=
    (exp_pos _).trans_le (Thm113B.ig_Z_bounds hG hφ hB').1
  by_cases hwi : w ∈ interior K
  · have hev : ∀ᶠ i in atTop, ws i ∈ K :=
      (hw.eventually (isOpen_interior.mem_nhds hwi)).mono fun i hi => interior_subset hi
    have hwK : w ∈ K := interior_subset hwi
    have hgt : Tendsto (fun i => g (ws i)) atTop (𝓝 (g w)) :=
      ((ing_continuousOn hG) w hwK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hw, hev⟩)
    have hφt : Tendsto (fun i => φs i (ws i)) atTop (𝓝 (φ w)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun i => |Lc| * dist (ws i) w + |φs i w - φ w|) atTop (𝓝 0) := by
        have h2 : Tendsto (fun i => dist (ws i) w) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hw
        have h3 : Tendsto (fun i => |φs i w - φ w|) atTop (𝓝 0) := by
          have := ((hlim w hwK).sub_const (φ w)).abs
          simpa using this
        simpa using (h2.const_mul |Lc|).add h3
      refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ h1
      filter_upwards [hev] with i hi
      rw [Real.norm_eq_abs]
      calc |φs i (ws i) - φ w| ≤ |φs i (ws i) - φs i w| + |φs i w - φ w| := abs_sub_le _ _ _
        _ ≤ |Lc| * dist (ws i) w + |φs i w - φ w| := by
            gcongr
            exact (hL i _ hi w hwK).trans
              (mul_le_mul_of_nonneg_right (le_abs_self Lc) dist_nonneg)
    exact (hgt.mul ((continuous_exp.tendsto _).comp hφt)).div hZ hZpos.ne'
  · have hwK : w ∉ K := by
      intro hwK
      exact hwf ⟨subset_closure hwK, hwi⟩
    have hev : ∀ᶠ i in atTop, ws i ∉ K :=
      hw.eventually (hG.compact.isClosed.isOpen_compl.mem_nhds hwK)
    rw [tiltD_zero hG.zero hwK]
    exact tendsto_const_nhds.congr' (hev.mono fun i hi => (tiltD_zero hG.zero hi).symm)

/-- Preimages of null sets under a coordinate of `embedT` are null (`m ≥ 1`). -/
lemma null_embedT {m : ℕ} (hm : 1 ≤ m) (s : E) {N : Set E} (hN : volume N = 0)
    (j : Fin (m + 1)) :
    (Measure.pi fun _ : Fin m => (volume : Measure E)) {y | embedT m s y j ∈ N} = 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · classical
    set k0 : Fin m := ⟨0, hm⟩
    let e : (Fin m → E) ≃ₗ[ℝ] (Fin m → E) :=
      LinearEquiv.ofInvolutive (tauL k0) (fun z => tauL_tauL k0 z)
    set τ : (Fin m → E) → (Fin m → E) := fun z => tauL k0 z + Pi.single k0 s
    have hτsum : ∀ z, s - ∑ i, τ z i = z k0 := fun z => by
      simp only [τ, Pi.add_apply, Finset.sum_add_distrib, sum_tauL, Finset.sum_pi_single',
        Finset.mem_univ, ite_true]
      abel
    set S := {y : Fin m → E | embedT m s y (Fin.last m) ∈ N}
    have hpre : τ ⁻¹' S = (fun z : Fin m → E => z k0) ⁻¹' N := by
      ext z
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, embedT, Fin.snoc_last, hτsum]
    have hnull : volume (τ ⁻¹' S) = 0 := by rw [hpre]; exact volume_eval_preimage_null hN k0
    have hτ : τ ⁻¹' S = e.toContinuousLinearEquiv ⁻¹' ((· + Pi.single k0 s) ⁻¹' S) := rfl
    rw [hτ, Measure.addHaar_preimage_continuousLinearEquiv, measure_preimage_add_right] at hnull
    rcases mul_eq_zero.1 hnull with h | h
    · exfalso
      rw [ENNReal.ofReal_eq_zero] at h
      have hdet := (e.toContinuousLinearEquiv.symm.toLinearEquiv.isUnit_det').ne_zero
      exact hdet (abs_nonpos_iff.1 h)
    · exact h
  · simp only [embedT, Fin.snoc_castSucc]
    exact volume_eval_preimage_null hN k

/-- The tuples of the hyperplane with a coordinate on the frontier of its body are null. -/
lemma lebT_frontier_null {m : ℕ} (hm : 1 ≤ m) (s : E) {Q : Fin (m + 1) → Set E}
    (hQc : ∀ j, Convex ℝ (Q j)) (a : Fin (m + 1) → E) (M : Fin (m + 1) → E ≃L[ℝ] E) :
    lebT m s {x | ∃ j, (M j).symm (x j - a j) ∈ frontier (Q j)} = 0 := by
  have hNj : ∀ j, volume {z : E | (M j).symm (z - a j) ∈ frontier (Q j)} = 0 := by
    intro j
    have h1 : {z : E | (M j).symm (z - a j) ∈ frontier (Q j)} =
        (affE (M j).symm (-(M j).symm (a j))) ⁻¹' frontier (Q j) := by
      ext z; simp [sub_eq_add_neg]
    rw [h1, ← Measure.map_apply (affE _ _).measurable isClosed_frontier.measurableSet,
      map_volume_affE, smul_apply, (hQc j).addHaar_frontier volume, smul_zero]
  have hcont : ∀ j, Continuous fun x : Fin (m + 1) → E => (M j).symm (x j - a j) := fun j =>
    (M j).symm.continuous.comp ((continuous_apply j).sub continuous_const)
  have hset : {x : Fin (m + 1) → E | ∃ j, (M j).symm (x j - a j) ∈ frontier (Q j)} =
      ⋃ j, (fun x : Fin (m + 1) → E => (M j).symm (x j - a j)) ⁻¹' frontier (Q j) := by
    ext x; simp
  have hmeas : MeasurableSet
      {x : Fin (m + 1) → E | ∃ j, (M j).symm (x j - a j) ∈ frontier (Q j)} := by
    rw [hset]
    exact MeasurableSet.iUnion fun j => (isClosed_frontier.preimage (hcont j)).measurableSet
  rw [lebT, Measure.map_apply (measurable_embedT m s) hmeas]
  have h2 : embedT m s ⁻¹' {x | ∃ j, (M j).symm (x j - a j) ∈ frontier (Q j)} =
      ⋃ j, {y | embedT m s y j ∈ {z : E | (M j).symm (z - a j) ∈ frontier (Q j)}} := by
    ext y; simp
  rw [h2]
  exact measure_iUnion_null fun j => null_embedT hm s (hNj j) j

end Continuity

section Converge

variable {A Lg r R : ℝ}

lemma prodW_integrable {m : ℕ} {B : ℝ} (hr : 0 < r) {Q : Fin (m + 1) → Set E}
    {q : Fin (m + 1) → E → ℝ} (hG : ∀ j, InG A Lg r R (Q j) (q j)) {φ : Fin (m + 1) → E → ℝ}
    (hφm : ∀ j, Measurable (φ j)) (hφB : ∀ j, ∀ v ∈ Q j, |φ j v| ≤ B)
    (a : Fin (m + 1) → E) (M : Fin (m + 1) → E ≃L[ℝ] E) (s : E) :
    Integrable (fun x => ∏ j, Wd q φ a M j (x j)) (lebT m s) := by
  obtain ⟨-, hhi, h0⟩ := Wd_bounds hr hG hφm hφB a M
  have hQ : ∀ j, IsCompact (Q j) := fun j => (hG j).compact
  have hBm := measurableSet_bodyS hQ a M
  set P := Set.univ.pi (bodyS Q a M)
  have hP : MeasurableSet P := MeasurableSet.univ_pi hBm
  have hfin : lebT m s P < ⊤ :=
    lebT_pi_lt_top m s hBm fun j => (isCompact_bodyS hQ a M j).measure_lt_top
  set C := (exp (A + 2 * B) / volume.real (Metric.closedBall (0 : E) r)) ^ (m + 1)
  refine Integrable.mono' ((integrable_indicator_iff hP).2
    (integrableOn_const (μ := lebT m s) (s := P) (C := C) hfin.ne))
    (Finset.measurable_prod _ fun j _ =>
      (Wd_meas hG hφm a M j).comp (measurable_pi_apply j)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ P
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun j _ => h0 j _)]
    calc ∏ j, Wd q φ a M j (x j) ≤
          ∏ _j : Fin (m + 1), exp (A + 2 * B) / volume.real (Metric.closedBall (0 : E) r) :=
          Finset.prod_le_prod₀ (fun j _ => h0 j _) fun j _ => hhi j _
      _ = C := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, C]
  · rw [Set.indicator_of_notMem hx, prod_eq_zero_of_not_mem_pi (Wd_zero hG a M) hx, norm_zero]

/-- Integrals against a conditioned product. -/
lemma integral_condMeas {m : ℕ} (s : E) {W : Fin (m + 1) → E → ℝ}
    (hWm : ∀ j, Measurable (W j)) (hW0 : ∀ j y, 0 ≤ W j y) (F : (Fin (m + 1) → E) → ℝ) :
    ∫ x, F x ∂(condMeas (lebT m s) W) =
      (∫ x, (∏ j, W j (x j)) * F x ∂(lebT m s)) / ∫ x, ∏ j, W j (x j) ∂(lebT m s) := by
  rw [condMeas, integral_density (condProdJ_meas hWm)
    (Eventually.of_forall fun x => condProdJ_nonneg hW0 x)]
  simp only [condProdJ, div_mul_eq_mul_div]
  rw [integral_div]

lemma condMeas_isProb {m : ℕ} (s : E) {W : Fin (m + 1) → E → ℝ} (hW0 : ∀ j y, 0 ≤ W j y)
    (hWi : Integrable (fun x => ∏ j, W j (x j)) (lebT m s))
    (hZ : 0 < ∫ x, ∏ j, W j (x j) ∂(lebT m s)) : IsProbabilityMeasure (condMeas (lebT m s) W) := by
  constructor
  rw [condMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 := ofReal_integral_eq_lintegral_ofReal
    (hWi.div_const (∫ x, ∏ j, W j (x j) ∂(lebT m s)))
    (Eventually.of_forall fun x => condProdJ_nonneg (lam := lebT m s) hW0 x)
  have h2 : (fun x => ENNReal.ofReal (condProdJ (lebT m s) W x)) =
      fun x => ENNReal.ofReal ((∏ j, W j (x j)) / ∫ x, ∏ j, W j (x j) ∂(lebT m s)) := rfl
  rw [h2, ← h1, integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- The normalising constant of a step is positive (the hyperplane meets the interiors of the
bodies, as `s` is the sum of their means). -/
lemma prodW_pos {m : ℕ} {B κ : ℝ} (hr : 0 < r) {Q : Fin (m + 1) → Set E}
    {q : Fin (m + 1) → E → ℝ} (hG : ∀ j, InG A Lg r R (Q j) (q j)) {φ : Fin (m + 1) → E → ℝ}
    (hφm : ∀ j, Measurable (φ j)) (hφB : ∀ j, ∀ v ∈ Q j, |φ j v| ≤ B)
    (a : Fin (m + 1) → E) (M : Fin (m + 1) → E ≃L[ℝ] E) (hκ : 0 < κ)
    (hMi : ∀ j, ‖((M j).symm : E →L[ℝ] E)‖ ≤ κ) :
    0 < ∫ x, ∏ j, Wd q φ a M j (x j) ∂(lebT m (∑ j, (a j + M j (meanD (q j))))) := by
  set b : Fin (m + 1) → E := fun j => a j + M j (meanD (q j))
  set s := ∑ j, b j
  obtain ⟨hlo, -, h0⟩ := Wd_bounds hr hG hφm hφB a M
  have hQ : ∀ j, IsCompact (Q j) := fun j => (hG j).compact
  have hBm := measurableSet_bodyS hQ a M
  set ρ0 := 2 * exp (-A) * r / (Module.finrank ℝ E + 1)
  have hρ0 : 0 < ρ0 := by positivity
  have hQball : ∀ j, Metric.closedBall (meanD (q j)) ρ0 ⊆ Q j := fun j => by
    obtain ⟨c0, hc0⟩ := (hG j).ball
    have := lemma111a (hG j).compact (hG j).convex hr hc0 (hG j).meas (hG j).low (hG j).up
      (by rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => (hG j).zero y hy,
        (hG j).int])
    rwa [show (∫ y in Q j, q j y • y) = meanD (q j) from
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [(hG j).zero y hy]]
      at this
  set ρ := ρ0 / κ
  have hρ : 0 < ρ := div_pos hρ0 hκ
  have hball : ∀ j, Metric.closedBall (b j) ρ ⊆ bodyS Q a M j := by
    intro j y hy
    refine hQball j ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have e1 : (M j).symm (y - a j) - meanD (q j) = (M j).symm (y - b j) := by
      simp only [b, map_sub, map_add, ContinuousLinearEquiv.symm_apply_apply]; abel
    rw [e1]
    calc ‖(M j).symm (y - b j)‖ ≤ ‖((M j).symm : E →L[ℝ] E)‖ * ‖y - b j‖ :=
          ((M j).symm : E →L[ℝ] E).le_opNorm _
      _ ≤ κ * ρ := mul_le_mul (hMi j) hy (norm_nonneg _) hκ.le
      _ = ρ0 := by simp only [ρ]; field_simp
  have hpos : ∀ x ∈ Set.univ.pi (bodyS Q a M), 0 < ∏ j, Wd q φ a M j (x j) := fun x hx =>
    Finset.prod_pos fun j _ => (div_pos (exp_pos _) (ball_vol_pos hr (hG j))).trans_le
      (hlo j _ (hx j (Set.mem_univ _)))
  rw [integral_pos_iff_support_of_nonneg (fun x => Finset.prod_nonneg fun j _ => h0 j _)
    (prodW_integrable hr hG hφm hφB a M s)]
  have hsub : Set.univ.pi (bodyS Q a M) ⊆ Function.support fun x => ∏ j, Wd q φ a M j (x j) :=
    fun x hx => (hpos x hx).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [lebT, Measure.map_apply (measurable_embedT m s) (MeasurableSet.univ_pi hBm)]
  set U : Set (Fin m → E) := Set.univ.pi fun i => Metric.ball (b (Fin.castSucc i)) (ρ / (m + 1))
  have hU : U ⊆ embedT m s ⁻¹' Set.univ.pi (bodyS Q a M) := by
    intro y hy j _
    have hρm : ρ / (m + 1) ≤ ρ := div_le_self hρ.le (by linarith)
    refine Fin.lastCases ?_ (fun k => ?_) j
    · refine hball _ ?_
      simp only [embedT, Fin.snoc_last, Metric.mem_closedBall, dist_eq_norm]
      have e2 : s - ∑ i, y i - b (Fin.last m) = ∑ i, (b (Fin.castSucc i) - y i) := by
        simp only [s, Fin.sum_univ_castSucc, Finset.sum_sub_distrib]; abel
      rw [e2]
      calc ‖∑ i, (b (Fin.castSucc i) - y i)‖ ≤ ∑ i, ‖b (Fin.castSucc i) - y i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin m, ρ / (m + 1) := Finset.sum_le_sum fun i _ => by
            have := hy i (Set.mem_univ _)
            rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at this
            exact this.le
        _ = m * (ρ / (m + 1)) := by simp
        _ ≤ ρ := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    · simp only [embedT, Fin.snoc_castSucc]
      exact hball _ (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hρm (hy k (Set.mem_univ _))))
  refine lt_of_lt_of_le ?_ (measure_mono hU)
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    (Metric.measure_ball_pos volume _ (by positivity)).ne')

end Converge

section Converge2

variable {A Lg r R : ℝ}

/-- Dominated convergence for the unnormalised integrals of the steps. -/
lemma num_tendsto {m : ℕ} (hm : 1 ≤ m) {B Lc κ : ℝ} (hr : 0 < r) {Q : Fin (m + 1) → Set E}
    {q : Fin (m + 1) → E → ℝ} (hG : ∀ j, InG A Lg r R (Q j) (q j))
    {φs : ℕ → Fin (m + 1) → E → ℝ} {φ : Fin (m + 1) → E → ℝ}
    (hφm : ∀ i j, Measurable (φs i j)) (hφm' : ∀ j, Measurable (φ j))
    (hB : ∀ i j, ∀ v ∈ Q j, |φs i j v| ≤ B) (hB' : ∀ j, ∀ v ∈ Q j, |φ j v| ≤ B)
    (hL : ∀ i j, ∀ v ∈ Q j, ∀ w ∈ Q j, |φs i j v - φs i j w| ≤ Lc * dist v w)
    (hlim : ∀ j, ∀ v ∈ Q j, Tendsto (fun i => φs i j v) atTop (𝓝 (φ j v)))
    {as : ℕ → Fin (m + 1) → E} {a : Fin (m + 1) → E} (has : Tendsto as atTop (𝓝 a))
    {Ms : ℕ → Fin (m + 1) → E ≃L[ℝ] E} {M : Fin (m + 1) → E ≃L[ℝ] E}
    (hMs : ∀ j, Tendsto (fun i => (Ms i j : E →L[ℝ] E)) atTop (𝓝 (M j : E →L[ℝ] E)))
    (hMi : ∀ i j, ‖((Ms i j).symm : E →L[ℝ] E)‖ ≤ κ)
    (s : E) {G : (Fin (m + 1) → E) → ℝ} (hGm : Measurable G) {CG : ℝ} (hGb : ∀ x, |G x| ≤ CG) :
    Tendsto (fun i => ∫ x, (∏ j, Wd q (φs i) (as i) (Ms i) j (x j)) * G x ∂(lebT m s)) atTop
      (𝓝 (∫ x, (∏ j, Wd q φ a M j (x j)) * G x ∂(lebT m s))) := by
  have hQ : ∀ j, IsCompact (Q j) := fun j => (hG j).compact
  obtain ⟨ρQ, hρQ⟩ : ∃ ρQ, ∀ j, ∀ v ∈ Q j, ‖v‖ ≤ ρQ := by
    obtain ⟨ρ, hρ⟩ := (isCompact_iUnion hQ).isBounded.subset_closedBall 0
    exact ⟨ρ, fun j v hv => by simpa using hρ (Set.mem_iUnion.2 ⟨j, hv⟩)⟩
  set Ca := ∑ j, (‖a j‖ + 1)
  set CM := ∑ j, (‖(M j : E →L[ℝ] E)‖ + 1)
  have hCM : 0 ≤ CM := Finset.sum_nonneg fun j _ => by positivity
  have hev : ∀ᶠ i in atTop, ∀ j, ‖as i j‖ ≤ Ca ∧ ‖(Ms i j : E →L[ℝ] E)‖ ≤ CM := by
    rw [eventually_all]
    intro j
    have h1 : ∀ᶠ i in atTop, ‖as i j‖ < ‖a j‖ + 1 :=
      ((continuous_norm.tendsto _).comp (tendsto_pi_nhds.1 has j)).eventually
        (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ i in atTop, ‖(Ms i j : E →L[ℝ] E)‖ < ‖(M j : E →L[ℝ] E)‖ + 1 :=
      ((continuous_norm.tendsto _).comp (hMs j)).eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with i hi1 hi2
    exact ⟨hi1.le.trans (Finset.single_le_sum (f := fun j => ‖a j‖ + 1)
      (fun j _ => by positivity) (Finset.mem_univ j)),
      hi2.le.trans (Finset.single_le_sum (f := fun j => ‖(M j : E →L[ℝ] E)‖ + 1)
        (fun j _ => by positivity) (Finset.mem_univ j))⟩
  set ρS := CM * ρQ + Ca
  set S : Set (Fin (m + 1) → E) := Set.univ.pi fun _ => Metric.closedBall (0 : E) ρS
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hSfin : lebT m s S < ⊤ := lebT_pi_lt_top m s (fun _ => measurableSet_closedBall)
    fun _ => measure_closedBall_lt_top
  set CW := exp (A + 2 * B) / volume.real (Metric.closedBall (0 : E) r)
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGb 0)
  have hCW : 0 ≤ CW := by positivity
  refine tendsto_integral_filter_of_dominated_convergence (S.indicator fun _ => CW ^ (m + 1) * CG)
    (Eventually.of_forall fun i => ((Finset.measurable_prod _ fun j _ =>
      (Wd_meas hG (hφm i) (as i) (Ms i) j).comp (measurable_pi_apply j)).mul
        hGm).aestronglyMeasurable) ?_
    ((integrable_indicator_iff hS).2 (integrableOn_const (μ := lebT m s) (s := S)
      (C := CW ^ (m + 1) * CG) hSfin.ne)) ?_
  · filter_upwards [hev] with i hi
    refine Eventually.of_forall fun x => ?_
    obtain ⟨-, hhi, h0⟩ := Wd_bounds hr hG (hφm i) (hB i) (as i) (Ms i)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun j _ => h0 j _)]
      refine mul_le_mul ?_ (hGb x) (abs_nonneg _) (by positivity)
      calc ∏ j, Wd q (φs i) (as i) (Ms i) j (x j) ≤ ∏ _j : Fin (m + 1), CW :=
            Finset.prod_le_prod₀ (fun j _ => h0 j _) fun j _ => hhi j _
        _ = CW ^ (m + 1) := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Set.indicator_of_notMem hx]
      have hz : ∏ j, Wd q (φs i) (as i) (Ms i) j (x j) = 0 := by
        simp only [S, Set.mem_pi, Set.mem_univ, true_implies, not_forall, Metric.mem_closedBall,
          dist_zero_right, not_le] at hx
        obtain ⟨j, hj⟩ := hx
        refine Finset.prod_eq_zero (Finset.mem_univ j)
          (Wd_zero hG (as i) (Ms i) j _ fun hmem => ?_)
        have hxj : x j = Ms i j ((Ms i j).symm (x j - as i j)) + as i j := by simp
        have hle : ‖x j‖ ≤ ρS := by
          rw [hxj]
          calc ‖Ms i j ((Ms i j).symm (x j - as i j)) + as i j‖ ≤
                ‖Ms i j ((Ms i j).symm (x j - as i j))‖ + ‖as i j‖ := norm_add_le _ _
            _ ≤ CM * ρQ + Ca := add_le_add (((Ms i j : E →L[ℝ] E).le_opNorm _).trans
                (mul_le_mul (hi j).2 (hρQ j _ hmem) (norm_nonneg _) hCM)) (hi j).1
        linarith
      rw [hz, zero_mul, norm_zero]
  · have hnull := lebT_frontier_null hm s (fun j => (hG j).convex) a M
    have hae : ∀ᵐ x ∂(lebT m s), ¬∃ j, (M j).symm (x j - a j) ∈ frontier (Q j) := by
      rw [ae_iff]; simpa only [not_not] using hnull
    filter_upwards [hae] with x hx
    refine (tendsto_finsetProd _ fun j _ => ?_).mul_const (G x)
    exact tilt_tendsto (hG j) (fun i => hφm i j) (hφm' j) (fun i => hB i j) (hB' j)
      (fun i => hL i j) (hlim j) (symm_tendsto (hMs j) (fun i => hMi i j)
        (tendsto_const_nhds.sub (tendsto_pi_nhds.1 has j))) (fun h => hx ⟨j, h⟩)

/-- **Continuity of the conditioned-product steps** in `(a, M, φ)`: if `a^{(i)} → a`,
`M_j^{(i)} → M_j` in operator norm (with `‖(M_j^{(i)})⁻¹‖ ≤ κ`) and the corrections `φ^{(i)}`,
bounded and equi-Lipschitz on the `Q_j`, converge pointwise on the `Q_j` to `φ`, then the steps
converge weakly (integrals of bounded continuous functions), provided the limit step has a
positive normalising constant (`n = m + 1 ≥ 2`). -/
theorem stepM_tendsto {m : ℕ} (hm : 1 ≤ m) {B Lc κ : ℝ} (hr : 0 < r) {Q : Fin (m + 1) → Set E}
    {q : Fin (m + 1) → E → ℝ} (hG : ∀ j, InG A Lg r R (Q j) (q j))
    {φs : ℕ → Fin (m + 1) → E → ℝ} {φ : Fin (m + 1) → E → ℝ}
    (hφm : ∀ i j, Measurable (φs i j)) (hφm' : ∀ j, Measurable (φ j))
    (hB : ∀ i j, ∀ v ∈ Q j, |φs i j v| ≤ B) (hB' : ∀ j, ∀ v ∈ Q j, |φ j v| ≤ B)
    (hL : ∀ i j, ∀ v ∈ Q j, ∀ w ∈ Q j, |φs i j v - φs i j w| ≤ Lc * dist v w)
    (hlim : ∀ j, ∀ v ∈ Q j, Tendsto (fun i => φs i j v) atTop (𝓝 (φ j v)))
    {as : ℕ → Fin (m + 1) → E} {a : Fin (m + 1) → E} (has : Tendsto as atTop (𝓝 a))
    {Ms : ℕ → Fin (m + 1) → E ≃L[ℝ] E} {M : Fin (m + 1) → E ≃L[ℝ] E}
    (hMs : ∀ j, Tendsto (fun i => (Ms i j : E →L[ℝ] E)) atTop (𝓝 (M j : E →L[ℝ] E)))
    (hMi : ∀ i j, ‖((Ms i j).symm : E →L[ℝ] E)‖ ≤ κ) (s : E)
    (hZ : 0 < ∫ x, ∏ j, Wd q φ a M j (x j) ∂(lebT m s)) (F : (Fin (m + 1) → E) →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, F x ∂(stepM m s q (φs i) (as i) (Ms i))) atTop
      (𝓝 (∫ x, F x ∂(stepM m s q φ a M))) := by
  have h0 := fun i => (Wd_bounds hr hG (hφm i) (hB i) (as i) (Ms i)).2.2
  have h0' := (Wd_bounds hr hG hφm' hB' a M).2.2
  have e1 : (fun i => ∫ x, F x ∂(stepM m s q (φs i) (as i) (Ms i))) = fun i =>
      (∫ x, (∏ j, Wd q (φs i) (as i) (Ms i) j (x j)) * F x ∂(lebT m s)) /
        ∫ x, ∏ j, Wd q (φs i) (as i) (Ms i) j (x j) ∂(lebT m s) :=
    funext fun i => integral_condMeas s (Wd_meas hG (hφm i) _ _) (h0 i) _
  rw [e1, stepM, integral_condMeas s (Wd_meas hG hφm' a M) h0']
  have hN := num_tendsto hm hr hG hφm hφm' hB hB' hL hlim has hMs hMi s F.continuous.measurable
    (CG := ‖F‖) (fun x => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm x)
  have hZ' := num_tendsto hm hr hG hφm hφm' hB hB' hL hlim has hMs hMi s
    (G := fun _ => (1 : ℝ)) measurable_const (CG := 1) (fun x => by simp)
  simp only [mul_one] at hZ'
  exact hN.div hZ' hZ.ne'

end Converge2

section Thm121b

variable {A Lg r R : ℝ}

/-- Arzelà–Ascoli: bounded equi-Lipschitz corrections on compact bodies have a subsequence that
converges pointwise on the bodies, to measurable corrections with the same bounds. -/
lemma exists_subseq_lip {m : ℕ} {Q : Fin (m + 1) → Set E} (hQ : ∀ j, IsCompact (Q j))
    {B Lc : ℝ} (φs : ℕ → Fin (m + 1) → E → ℝ) (hB : ∀ i j, ∀ v ∈ Q j, |φs i j v| ≤ B)
    (hL : ∀ i j, ∀ v ∈ Q j, ∀ w ∈ Q j, |φs i j v - φs i j w| ≤ Lc * dist v w) :
    ∃ φ : Fin (m + 1) → E → ℝ, ∃ ms : ℕ → ℕ, StrictMono ms ∧ (∀ j, Measurable (φ j)) ∧
      (∀ j, ∀ v ∈ Q j, |φ j v| ≤ B) ∧
      (∀ j, ∀ v ∈ Q j, ∀ w ∈ Q j, |φ j v - φ j w| ≤ Lc * dist v w) ∧
      ∀ j, ∀ v ∈ Q j, Tendsto (fun k => φs (ms k) j v) atTop (𝓝 (φ j v)) := by
  have hcs : ∀ j, CompactSpace (Q j) := fun j => isCompact_iff_compactSpace.1 (hQ j)
  have hcont : ∀ i j, Continuous fun v : Q j => φs i j v := fun i j =>
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_of_lip (hL i j))
  let ψ : ℕ → (j : Fin (m + 1)) → (Q j →ᵇ ℝ) := fun i j =>
    BoundedContinuousFunction.mkOfCompact ⟨fun v : Q j => φs i j v, hcont i j⟩
  let Aj : (j : Fin (m + 1)) → Set (Q j →ᵇ ℝ) := fun j =>
    {f | (∀ v, |f v| ≤ B) ∧ ∀ v w, |f v - f w| ≤ Lc * dist v w}
  have hAc : ∀ j, IsCompact (closure (Aj j)) := by
    intro j
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc (Aj j)
      (fun f v hf => abs_le.1 (hf.1 v)) ?_
    refine Metric.equicontinuous_of_continuity_modulus (fun t => |Lc| * t)
      ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)) _ fun v w f => ?_
    rw [Real.dist_eq]
    exact (f.2.2 v w).trans (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
  have hmem : ∀ i, ψ i ∈ Set.univ.pi fun j => closure (Aj j) := fun i j _ =>
    subset_closure ⟨fun v => hB i j v v.2, fun v w => hL i j v v.2 w w.2⟩
  obtain ⟨g, -, ms, hms, hlim⟩ := (isCompact_univ_pi hAc).tendsto_subseq hmem
  have hpt : ∀ j (v : Q j), Tendsto (fun k => φs (ms k) j v) atTop (𝓝 (g j v)) := by
    intro j v
    have hc : Continuous fun F : ((j : Fin (m + 1)) → (Q j →ᵇ ℝ)) => F j v :=
      (BoundedContinuousFunction.lipschitz_eval_const v).continuous.comp (continuous_apply j)
    exact (hc.tendsto g).comp hlim
  classical
  let φ : Fin (m + 1) → E → ℝ := fun j v => if h : v ∈ Q j then g j ⟨v, h⟩ else 0
  have hφQ : ∀ j v (h : v ∈ Q j), φ j v = g j ⟨v, h⟩ := fun j v h => by simp [φ, h]
  have hlimQ : ∀ j, ∀ v ∈ Q j, Tendsto (fun k => φs (ms k) j v) atTop (𝓝 (φ j v)) :=
    fun j v hv => by rw [hφQ j v hv]; exact hpt j ⟨v, hv⟩
  have hBφ : ∀ j, ∀ v ∈ Q j, |φ j v| ≤ B := fun j v hv =>
    le_of_tendsto' ((continuous_abs.tendsto _).comp (hlimQ j v hv)) fun k => hB _ j v hv
  have hLφ : ∀ j, ∀ v ∈ Q j, ∀ w ∈ Q j, |φ j v - φ j w| ≤ Lc * dist v w :=
    fun j v hv w hw => le_of_tendsto' ((continuous_abs.tendsto _).comp
      ((hlimQ j v hv).sub (hlimQ j w hw))) fun k => hL _ j v hv w hw
  have hφm : ∀ j, Measurable (φ j) := by
    intro j
    have h1 : φ j = (Q j).piecewise (φ j) 0 := by
      funext v
      by_cases hv : v ∈ Q j
      · rw [Set.piecewise_eq_of_mem _ _ _ hv]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hv]; simp [φ, hv]
    rw [h1]
    exact (continuousOn_of_lip (hLφ j)).measurable_piecewise continuousOn_const
      (hQ j).isClosed.measurableSet
  exact ⟨φ, ms, hms, hφm, hBφ, hLφ, hlimQ⟩

lemma densMeas_isProb {K : Set E} {g : E → ℝ} (hG : InG A Lg r R K g) :
    IsProbabilityMeasure (densMeas g) := by
  constructor
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    by_cases hy : y ∈ K
    · exact (hG.gpos hy).le
    · rw [hG.zero y hy]
  rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hG.integrable (Eventually.of_forall hg0), hG.int,
    ENNReal.ofReal_one]

/-- The laws `k(y, ·)` depend weakly continuously on `(a, M)`. -/
lemma affLaw_tendsto {g : E → ℝ} {K : Set E} (hG : InG A Lg r R K g) {as : ℕ → E} {a : E}
    (has : Tendsto as atTop (𝓝 a)) {Ms : ℕ → E ≃L[ℝ] E} {M : E ≃L[ℝ] E}
    (hMs : Tendsto (fun i => (Ms i : E →L[ℝ] E)) atTop (𝓝 (M : E →L[ℝ] E))) (G : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ y, G y ∂(affLaw g (as i) (Ms i))) atTop
      (𝓝 (∫ y, G y ∂(affLaw g a M))) := by
  have := densMeas_isProb hG
  have hmeas : ∀ (b : E) (L : E ≃L[ℝ] E), Measurable fun v : E => b + L v := fun b L =>
    (continuous_const.add L.continuous).measurable
  have e : ∀ (b : E) (L : E ≃L[ℝ] E),
      ∫ y, G y ∂(affLaw g b L) = ∫ v, G (b + L v) ∂(densMeas g) := fun b L =>
    integral_map (hmeas b L).aemeasurable G.continuous.aestronglyMeasurable
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖G‖)
    (Eventually.of_forall fun i => (G.continuous.measurable.comp (hmeas _ _)).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun v => G.norm_coe_le_norm _)
    (integrable_const _) (Eventually.of_forall fun v => ?_)
  exact (G.continuous.tendsto _).comp
    (has.add (((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp hMs))

/-- A joint mix of laws of `b_j + L_j V_j` that lie in `K_j`, with sum `s`, lives on `𝒯(K; s)`. -/
lemma mix_compl_tset {m : ℕ} {K : Fin (m + 1) → Set E} (hK : ∀ j, MeasurableSet (K j)) {s : E}
    {Q : Fin (m + 1) → Set E} {q : Fin (m + 1) → E → ℝ} (hG : ∀ j, InG A Lg r R (Q j) (q j))
    {b : Fin (m + 1) → E} {L : Fin (m + 1) → E ≃L[ℝ] E} (hbK : ∀ j, ∀ v ∈ Q j, b j + L j v ∈ K j)
    {μ : Measure (Fin (m + 1) → E)} (hmix : IsJointMix (fun j => affLaw (q j) (b j) (L j)) μ)
    (hsum : ∀ᵐ x ∂μ, ∑ j, x j = s) : μ (tset K s)ᶜ = 0 := by
  refine measure_mono_null (compl_tset_subset K s) (measure_union_null
    (measure_iUnion_null fun j => ?_) (ae_iff.1 hsum))
  have hA : Measurable fun v : E => b j + L j v :=
    (continuous_const.add (L j).continuous).measurable
  rw [← Measure.map_apply (measurable_pi_apply j) (hK j).compl, hmix.2.2 j]
  show affLaw (q j) (b j) (L j) (K j)ᶜ = 0
  rw [affLaw, Measure.map_apply hA (hK j).compl]
  have hQc : MeasurableSet (Q j)ᶜ := (hG j).compact.isClosed.measurableSet.compl
  refine measure_mono_null (show _ ⊆ (Q j)ᶜ from fun v hv hvQ => hv (hbK j v hvQ)) ?_
  rw [densMeas, withDensity_apply _ hQc]
  rw [setLIntegral_congr_fun hQc (g := fun _ => 0) (fun y hy => by simp [(hG j).zero y hy])]
  simp

/-- **Theorem 121 (b)** (`mk:thm:large`), given Tychonoff's fixed point theorem. Let `a_j` and
`M_j` be continuous on the compact sets `K_j`, and let `k_j` be kernels with
`k_j(y, ·) = affLaw q_j (a_j y) (M_j y)` (the law of `a_j(y) + M_j(y) V`, `V ∼ q_j`) on `K_j`.
For `n = m + 1 ≥ N` there is a Markov kernel `P` on tuples whose step from every `x ∈ 𝒯` is the
conditioned-product joint mix `P(x, ·)` of Theorem 121 (a) (`stepA`, corrections bounded by
`ε_n`), such that `x ↦ P(x, ·)` is weakly continuous on `𝒯` (this discharges the hypothesis
`hfel` of `Mixes.thm121_b`), the chain with kernel `P` is a Markov joint mix of `k_1, …, k_n`
(`IsMarkovStep`), and it has an invariant law `ν` on `𝒯` under which every coordinate is
stationary. The kernels `k_j` may have several invariant laws. -/
theorem thm121_b_full (hS : Thm113B.TychonoffFP.{u}) {κ : ℝ} (hA : 0 ≤ A) (hLg : 0 ≤ Lg)
    (hr : 0 < r) (hrR : r ≤ R) (hκ : 1 ≤ κ) :
    ∃ N : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ m : ℕ, N ≤ m + 1 → ∀ (Q : Fin (m + 1) → Set E) (q : Fin (m + 1) → E → ℝ),
      (∀ j, InG A Lg r R (Q j) (q j)) →
      ∀ (K : Fin (m + 1) → Set E), (∀ j, IsCompact (K j)) → ∀ (a : Fin (m + 1) → E → E)
        (M : Fin (m + 1) → E → E ≃L[ℝ] E) (Γ : E →L[ℝ] E) (c : Fin (m + 1) → E) (s : E),
      (∀ j, ContinuousOn (a j) (K j)) →
      (∀ j, ContinuousOn (fun y => (M j y : E →L[ℝ] E)) (K j)) →
      (∀ j y, ‖(M j y : E →L[ℝ] E)‖ ≤ κ) → (∀ j y, ‖((M j y).symm : E →L[ℝ] E)‖ ≤ κ) →
      (∀ j, ∀ y ∈ K j, ∀ v ∈ Q j, a j y + M j y v ∈ K j) →
      (∀ j, ∀ y ∈ K j, a j y + M j y (meanD (q j)) = Γ y + c j) → Γ s + ∑ j, c j = s →
      (tset K s).Nonempty → ∀ k : Fin (m + 1) → Kernel E E,
      (∀ j, ∀ y ∈ K j, k j y = affLaw (q j) (a j y) (M j y)) →
      ∃ P : Kernel (Fin (m + 1) → E) (Fin (m + 1) → E), ∃ _ : IsMarkovKernel P,
        IsMarkovStep k (tset K s) P ∧ ContinuousOn (kPM P) (tset K s) ∧
        (∀ x ∈ tset K s, ∃ φ : Fin (m + 1) → E → ℝ, (∀ j, Measurable (φ j)) ∧
          (∀ j, ∀ v ∈ Q j, |φ j v| ≤ ε (m + 1)) ∧ (∀ j, SupLipLE (Q j) (φ j) (κ * ε (m + 1))) ∧
          P x = stepA m q φ (fun j => a j (x j)) (fun j => M j (x j))) ∧
        ∃ ν : Measure (Fin (m + 1) → E), IsProbabilityMeasure ν ∧ ν (tset K s)ᶜ = 0 ∧
          P ∘ₘ ν = ν ∧ (∀ j, k j ∘ₘ ν.map (fun y => y j) = ν.map (fun y => y j)) ∧
          ∀ t j, (kpow P t ∘ₘ ν).map (fun y => y j) = ν.map (fun y => y j) := by
  obtain ⟨N, ε, hε, H⟩ := exists_step (E := E) (Thm113B.thm113 hS) hA hLg hr hrR hκ
  refine ⟨max N 2, ε, hε, fun m hm Q q hG K hK a M Γ c s ha hMc hM hMi haK hmean hs hTne k
    hk => ?_⟩
  have hm1 : 1 ≤ m := by have := le_of_max_le_right hm; omega
  have hmN : N ≤ m + 1 := le_of_max_le_left hm
  have hκ0 : 0 < κ := by linarith
  set T := tset K s with hTdef
  have hTc : IsClosed T := (isCompact_tset hK s).isClosed
  let Good : (Fin (m + 1) → E) → (Fin (m + 1) → E → ℝ) → Prop := fun x φ =>
    (∀ j, Measurable (φ j)) ∧ (∀ j, ∀ v ∈ Q j, |φ j v| ≤ ε (m + 1)) ∧
    (∀ j, SupLipLE (Q j) (φ j) (κ * ε (m + 1))) ∧
    IsJointMix (fun j => affLaw (q j) (a j (x j)) (M j (x j)))
      (stepM m s q φ (fun j => a j (x j)) (fun j => M j (x j)))
  have hex : ∀ x ∈ T, ∃ φ, Good x φ := by
    intro x hx
    obtain ⟨φ, hφm, -, hφB, hφL, hmix⟩ := H m hmN Q q hG (fun j => a j (x j))
      (fun j => M j (x j)) (fun j => hM j _) (fun j => hMi j _)
    rw [sum_step_eq hmean hs hx] at hmix
    exact ⟨φ, hφm, hφB, hφL, hmix⟩
  classical
  let φx : (Fin (m + 1) → E) → Fin (m + 1) → E → ℝ := fun x =>
    if hx : x ∈ T then Classical.choose (hex x hx) else 0
  have hφx : ∀ x ∈ T, Good x (φx x) := fun x hx => by
    simp only [φx, dite_eq_left hx]; exact Classical.choose_spec (hex x hx)
  have hmg : ∀ y ∈ T, ∀ j, (stepM m s q (φx y) (fun j => a j (y j))
      (fun j => M j (y j))).map (fun z => z j) = affLaw (q j) (a j (y j)) (M j (y j)) :=
    fun y hy j => (hφx y hy).2.2.2.2.2 j
  let μ0 : ProbabilityMeasure (Fin (m + 1) → E) := ⟨Measure.dirac 0, inferInstance⟩
  let f : (Fin (m + 1) → E) → ProbabilityMeasure (Fin (m + 1) → E) := fun x =>
    if hx : x ∈ T then
      ⟨stepM m s q (φx x) (fun j => a j (x j)) (fun j => M j (x j)), (hφx x hx).2.2.2.1⟩
    else μ0
  have hf : ∀ x ∈ T, (f x : Measure (Fin (m + 1) → E)) =
      stepM m s q (φx x) (fun j => a j (x j)) (fun j => M j (x j)) := fun x hx => by
    have h1 : f x = ⟨stepM m s q (φx x) (fun j => a j (x j)) (fun j => M j (x j)),
      (hφx x hx).2.2.2.1⟩ := dite_eq_left hx
    rw [h1]; rfl
  -- the core of the continuity: subsequences
  have hcore : ∀ x ∈ T, ∀ xs : ℕ → Fin (m + 1) → E, (∀ n, xs n ∈ T) →
      Tendsto xs atTop (𝓝 x) →
      ∃ ms : ℕ → ℕ, StrictMono ms ∧ Tendsto (fun k => f (xs (ms k))) atTop (𝓝 (f x)) := by
    intro x hx xs hxs hxlim
    have hB : ∀ i j, ∀ v ∈ Q j, |φx (xs i) j v| ≤ ε (m + 1) := fun i => (hφx _ (hxs i)).2.1
    have hL : ∀ i j, ∀ v ∈ Q j, ∀ w ∈ Q j,
        |φx (xs i) j v - φx (xs i) j w| ≤ κ * ε (m + 1) * dist v w := by
      intro i j v hv w hw
      obtain ⟨S0, Lc, hS0, hL0, -, hL, hSL⟩ := (hφx _ (hxs i)).2.2.1 j
      exact (hL v hv w hw).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    obtain ⟨φ, ms, hms, hφm, hφB, hφL, hlim⟩ :=
      exists_subseq_lip (fun j => (hG j).compact) (fun i => φx (xs i)) hB hL
    refine ⟨ms, hms, ?_⟩
    have hys : Tendsto (fun k => xs (ms k)) atTop (𝓝 x) := hxlim.comp hms.tendsto_atTop
    have hxj : ∀ j, x j ∈ K j := fun j => hx.1 j (Set.mem_univ _)
    have hyj : ∀ k j, xs (ms k) j ∈ K j := fun k j => (hxs (ms k)).1 j (Set.mem_univ _)
    have hyjt : ∀ j, Tendsto (fun k => xs (ms k) j) atTop (𝓝[K j] (x j)) := fun j =>
      tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.1 hys j, Eventually.of_forall fun k => hyj k j⟩
    have has : Tendsto (fun k j => a j (xs (ms k) j)) atTop (𝓝 fun j => a j (x j)) :=
      tendsto_pi_nhds.2 fun j => ((ha j) (x j) (hxj j)).tendsto.comp (hyjt j)
    have hMs : ∀ j, Tendsto (fun k => (M j (xs (ms k) j) : E →L[ℝ] E)) atTop
        (𝓝 (M j (x j) : E →L[ℝ] E)) := fun j => ((hMc j) (x j) (hxj j)).tendsto.comp (hyjt j)
    have hZ := prodW_pos hr hG hφm hφB (fun j => a j (x j)) (fun j => M j (x j)) hκ0
      (fun j => hMi j _)
    rw [sum_step_eq hmean hs hx] at hZ
    have hconv := stepM_tendsto hm1 hr hG (fun k => (hφx _ (hxs (ms k))).1) hφm
      (fun k => hB (ms k)) hφB (fun k => hL (ms k)) hlim has hMs (fun k j => hMi j _) s hZ
    set μinf := stepM m s q φ (fun j => a j (x j)) (fun j => M j (x j)) with hμinf
    have hW0 := (Wd_bounds hr hG hφm hφB (fun j => a j (x j)) (fun j => M j (x j))).2.2
    have hprob : IsProbabilityMeasure μinf :=
      condMeas_isProb s hW0 (prodW_integrable hr hG hφm hφB _ _ s) hZ
    have hmarg : ∀ j, μinf.map (fun y => y j) = affLaw (q j) (a j (x j)) (M j (x j)) := by
      intro j
      have hfin2 : IsFiniteMeasure (affLaw (q j) (a j (x j)) (M j (x j))) := by
        have := (hφx x hx).2.2.2.1
        rw [← hmg x hx j]; infer_instance
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
      have h1 := hconv (G.compContinuous ⟨fun y => y j, continuous_apply j⟩)
      have h2 : (fun k => ∫ y, (G.compContinuous ⟨fun y => y j, continuous_apply j⟩) y
          ∂(stepM m s q (φx (xs (ms k))) (fun j => a j (xs (ms k) j))
            (fun j => M j (xs (ms k) j)))) =
          fun k => ∫ y, G y ∂(affLaw (q j) (a j (xs (ms k) j)) (M j (xs (ms k) j))) := by
        funext k
        rw [← hmg _ (hxs (ms k)) j, integral_map (measurable_pi_apply j).aemeasurable
          G.continuous.aestronglyMeasurable]
        rfl
      rw [h2] at h1
      have h3 := affLaw_tendsto (hG j) (tendsto_pi_nhds.1 has j) (hMs j) G
      rw [integral_map (measurable_pi_apply j).aemeasurable G.continuous.aestronglyMeasurable]
      exact tendsto_nhds_unique h1 h3
    have hmixinf : IsJointMix (fun j => affLaw (q j) (a j (x j)) (M j (x j))) μinf :=
      ⟨hprob, ⟨s, ae_condMeas (ae_sum_lebT m s)⟩, hmarg⟩
    have heq : μinf = (f x : Measure (Fin (m + 1) → E)) := by
      rw [hf x hx]
      exact stepM_unique hr hG hφm hφB (hφx x hx).1 (hφx x hx).2.1 _ _ s _ hmixinf
        (hφx x hx).2.2.2
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    have e1 : (fun k => ∫ ω, F ω ∂(f (xs (ms k)) : Measure (Fin (m + 1) → E))) =
        fun k => ∫ ω, F ω ∂(stepM m s q (φx (xs (ms k))) (fun j => a j (xs (ms k) j))
          (fun j => M j (xs (ms k) j))) := funext fun k => by rw [hf _ (hxs (ms k))]
    rw [e1, ← heq]
    exact hconv F
  have hcontf : ContinuousOn f T := by
    intro x hx
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (tendsto_nhdsWithin_iff.1 hns).2
    have hlim0 : Tendsto (fun n => ns (n + n0)) atTop (𝓝 x) :=
      (tendsto_nhdsWithin_iff.1 hns).1.comp (tendsto_add_atTop_nat n0)
    obtain ⟨ms, -, hms⟩ := hcore x hx (fun n => ns (n + n0)) (fun n => hn0 _ (by omega)) hlim0
    exact ⟨fun k => ms k + n0, hms⟩
  have hfm : ∀ Fs : Set (ProbabilityMeasure (Fin (m + 1) → E)), IsClosed Fs →
      MeasurableSet (f ⁻¹' Fs) := by
    intro Fs hFs
    have e : f ⁻¹' Fs = (T ∩ f ⁻¹' Fs) ∪ (Tᶜ ∩ {_x | μ0 ∈ Fs}) := by
      ext x
      by_cases hx : x ∈ T
      · simp [hx]
      · have h1 : f x = μ0 := dite_eq_right hx
        simp [hx, h1]
    rw [e]
    exact (hcontf.preimage_isClosed_of_isClosed hTc hFs).measurableSet.union
      (hTc.measurableSet.compl.inter (MeasurableSet.const _))
  obtain ⟨P, hPm, hPf⟩ := BorelSelect.exists_kernel_of_closed_measurable f hfm
  have hPx : ∀ x ∈ T, P x = stepM m s q (φx x) (fun j => a j (x j)) (fun j => M j (x j)) :=
    fun x hx => by rw [← hf x hx, ← hPf x]; rfl
  have hstep : IsMarkovStep k T P := by
    intro x hx
    have hmix := (hφx x hx).2.2.2
    refine ⟨?_, fun j => ?_⟩
    · rw [hPx x hx]
      exact mix_compl_tset (fun j => (hK j).isClosed.measurableSet) hG
        (fun j v hv => haK j _ (hx.1 j (Set.mem_univ _)) v hv) hmix
        (ae_condMeas (ae_sum_lebT m s))
    · rw [hPx x hx, hmg x hx j, hk j _ (hx.1 j (Set.mem_univ _))]
  have hfel : ContinuousOn (kPM P) T := by
    have : kPM P = f := funext hPf
    rw [this]; exact hcontf
  obtain ⟨ν, hν, hνT, hinv, hk1, hk2⟩ := thm121_b hK hTne k P hstep hfel
  refine ⟨P, hPm, hstep, hfel, fun x hx => ⟨φx x, (hφx x hx).1, (hφx x hx).2.1,
    (hφx x hx).2.2.1, ?_⟩, ν, hν, hνT, hinv, hk1, hk2⟩
  rw [hPx x hx, stepA_eq m q (φx x) _ _ (sum_step_eq hmean hs hx)]

end Thm121b

section Rem124

/-- **Remark 124** (`mk:rem:markov`). Let `k_j(y, ·)` be the law of `Γ y + c_j + W` with `W ∼ ν_j`,
let `Γ s + ∑ c_j = s`, and let `ω` be a joint mix of `ν_1, …, ν_n` with sum `0`. The kernel `P` on
tuples that draws one `(W_1, …, W_n) ∼ ω` afresh and moves to `(Γ x_j + c_j + W_j)_j` is a Markov
kernel and a step of a Markov joint mix of `k_1, …, k_n` on the hyperplane `{∑ x_j = s}`: the
chain `Y_j(t + 1) = Γ Y_j(t) + c_j + W_j(t)` with independent `W(t) ∼ ω`. -/
theorem rem124 {n : ℕ} (Γ : E →L[ℝ] E) (c : Fin n → E) (s : E) (hs : Γ s + ∑ j, c j = s)
    (ν : Fin n → Measure E) (ω : Measure (Fin n → E)) (hω : IsJointMix ν ω)
    (hω0 : ∀ᵐ w ∂ω, ∑ j, w j = 0) (k : Fin n → Kernel E E)
    (hk : ∀ j y, k j y = (ν j).map (fun w => Γ y + c j + w)) :
    ∃ P : Kernel (Fin n → E) (Fin n → E), IsMarkovKernel P ∧
      (∀ x, P x = ω.map (fun w j => Γ (x j) + c j + w j)) ∧
      IsMarkovStep k {x | ∑ j, x j = s} P := by
  have hprob : IsProbabilityMeasure ω := hω.1
  set G : (Fin n → E) × (Fin n → E) → (Fin n → E) := fun p j => Γ (p.1 j) + c j + p.2 j
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun j => ?_
    exact ((Γ.continuous.measurable.comp ((measurable_pi_apply j).comp measurable_fst)).add_const
      _).add ((measurable_pi_apply j).comp measurable_snd)
  have hg : ∀ x : Fin n → E, Measurable fun w : Fin n → E => fun j => Γ (x j) + c j + w j :=
    fun x => hG.comp measurable_prodMk_left
  set P : Kernel (Fin n → E) (Fin n → E) :=
    Kernel.map (Kernel.deterministic id measurable_id ×ₖ Kernel.const _ ω) G
  have hP : ∀ x, P x = ω.map (fun w j => Γ (x j) + c j + w j) := by
    intro x
    simp only [P]
    rw [Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hG measurable_prodMk_left]
    rfl
  have hPm : IsMarkovKernel P := Kernel.IsMarkovKernel.map _ hG
  refine ⟨P, hPm, hP, fun x hx => ⟨?_, fun j => ?_⟩⟩
  · have hS : MeasurableSet {x : Fin n → E | ∑ j, x j = s}ᶜ :=
      (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j)
        continuous_const).measurableSet.compl
    rw [hP, Measure.map_apply (hg x) hS]
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 hω0)
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq] at hw ⊢
    intro h0
    apply hw
    simp only [Finset.sum_add_distrib, h0, add_zero, ← map_sum]
    rw [show ∑ j, x j = s from hx, hs]
  · rw [hP, Measure.map_map (measurable_pi_apply j) (hg x), hk, ← hω.2.2 j,
      Measure.map_map (measurable_const_add (Γ (x j) + c j)) (measurable_pi_apply j)]
    rfl

end Rem124

end Mixes.MarkovLarge
