import Mixes.Thm113B
import Mixes.John
import Mixes.Masking

/-!
# Theorem 113, Corollaries 114 and 115 and Proposition 117 with Lipschitz corrections

The statements `Large.Thm113`, `Thm113B.cor114'` (and `JohnUncond.cor114_uncond`) and
`Thm113B.cor115'` were compared, claim by claim, with Theorem 113 (`jl:thm:main`),
Corollaries 114 (`jl:cor:density`) and 115 (`jl:cor:weights`) and Proposition 117
(`jl:prop:mask`). Corollaries 114 and 115 claim *Lipschitz* corrections `φ`; the earlier
declarations conclude only `sup_K |φ| ≤ ε_n`. This file proves the full claims, with Tychonoff's
fixed point theorem (`Thm113B.TychonoffFP`) as the only hypothesis (John's theorem is
`John.johnThm`):

* `thm113_meas`: Theorem 113, with corrections that are in addition measurable and zero off
  `K_j` (the paper's `φ_j` are functions on `K_j`; this is an extension by `0`);
* `cor114_lip`: Corollary 114 with a measurable `φ`, zero off `K`, `sup_K |φ| ≤ ε_n`, `φ`
  Lipschitz on `K` with a constant `Lc` such that `ρ Lc ≤ d ε_n` for every ball of radius `ρ`
  in `K`, and `∫ φ g = 0`; `cor114_cm`: `g` is `n`-completely mixable for `n ≥ N`;
* `cor115_lip`: Corollary 115 with measurable `φ_j`, zero off `K_j`, `∫ φ_j g_j = 0` and
  `sup_{K_j} |φ_j| + Lip(φ_j) ≤ ε_n`;
* `prop117_lip`: Proposition 117(b) for the joint mixes of Theorem 113 (`L' ≤ L + ε_n`) with
  Theorem 113 discharged.
-/

open MeasureTheory Real RealInnerProductSpace Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace Mixes.Thm113Lip

universe u

open Mixes.Large

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The tilted density depends only on the values of `φ` on a set outside which `g` vanishes. -/
lemma tiltD_congr' {g φ φ' : E → ℝ} {K : Set E} (hz : ∀ y ∉ K, g y = 0)
    (h : ∀ y ∈ K, φ y = φ' y) : tiltD g φ = tiltD g φ' := by
  have hp : ∀ y, g y * exp (φ y) = g y * exp (φ' y) := fun y => by
    by_cases hy : y ∈ K
    · rw [h y hy]
    · simp [hz y hy]
  funext y; simp only [tiltD, hp]

/-- A function that is Lipschitz on a closed set `K`, extended by `0`, is measurable. -/
lemma measurable_piecewise_lip {K : Set E} (hK : IsClosed K) {φ : E → ℝ} {Lc : ℝ}
    (hφ : ∀ x ∈ K, ∀ y ∈ K, |φ x - φ y| ≤ Lc * dist x y) [∀ y, Decidable (y ∈ K)] :
    Measurable (K.piecewise φ 0) := by
  have hc : ContinuousOn φ K :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Lc) fun x hx y hy => by
      rw [Real.dist_eq]
      exact (hφ x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Lc)
        dist_nonneg)).continuousOn
  exact hc.measurable_piecewise continuousOn_const hK.measurableSet

/-- `SupLipLE` depends only on the values on `K`. -/
lemma supLipLE_congr {K : Set E} {φ φ' : E → ℝ} {ε : ℝ} (h : ∀ y ∈ K, φ y = φ' y)
    (hφ : SupLipLE K φ' ε) : SupLipLE K φ ε := by
  obtain ⟨S, Lc, hS0, hL0, hS, hL, hSL⟩ := hφ
  refine ⟨S, Lc, hS0, hL0, fun y hy => ?_, fun x hx y hy => ?_, hSL⟩
  · rw [h y hy]; exact hS y hy
  · rw [h x hx, h y hy]; exact hL x hx y hy

lemma supLipLE_nonneg {K : Set E} {φ : E → ℝ} {ε : ℝ} (hφ : SupLipLE K φ ε) : 0 ≤ ε := by
  obtain ⟨S, Lc, hS0, hL0, -, -, hSL⟩ := hφ
  linarith

/-- **Theorem 113** (`jl:thm:main`), given Tychonoff's fixed point theorem, with corrections
`φ_j` that are measurable and vanish off `K_j`: for `A, L ≥ 0` and `0 < r ≤ R` there are `N` and
`ε_n → 0` such that for `n ≥ N` and `(K_j, g_j) ∈ 𝒢_d(A, L, r, R)` there are such `φ_j` with
`∫ φ_j g_j = 0` and `sup |φ_j| + Lip(φ_j) ≤ ε_n` on `K_j`, for which the conditioned product of
the `g_j e^{φ_j} / ∫ g_j e^{φ_j}` on `𝒯(K_1, …, K_n; ∑ m_{g_j})` is a joint mix of
`g_1, …, g_n` whose density is bounded below by a positive constant on `𝒯`. -/
theorem thm113_meas (hS : Thm113B.TychonoffFP.{u}) {A L r R : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hr : 0 < r) (hrR : r ≤ R) :
    ∃ N : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ m : ℕ, N ≤ m + 1 → ∀ (K : Fin (m + 1) → Set E) (g : Fin (m + 1) → E → ℝ),
      (∀ j, InG A L r R (K j) (g j)) →
      ∃ φ : Fin (m + 1) → E → ℝ, (∀ j, Measurable (φ j)) ∧ (∀ j, ∀ y ∉ K j, φ j y = 0) ∧
        (∀ j, ∫ y in K j, φ j y * g j y = 0) ∧
        (∀ j, SupLipLE (K j) (φ j) (ε (m + 1))) ∧
        IsJointMix (fun j => densMeas (g j))
          (condMeas (lebT m (∑ j, meanD (g j))) fun j => tiltD (g j) (φ j)) ∧
        ∃ c > 0, ∀ x : Fin (m + 1) → E, (∀ j, x j ∈ K j) → ∑ j, x j = ∑ j, meanD (g j) →
          c ≤ condProdJ (lebT m (∑ j, meanD (g j))) (fun j => tiltD (g j) (φ j)) x := by
  classical
  obtain ⟨N, ε, hε, H⟩ := Thm113B.thm113 (E := E) hS A L r R hA hL hr hrR
  refine ⟨N, ε, hε, fun m hm K g hG => ?_⟩
  obtain ⟨φ', h0, hb, hmix, c, hc, hlow⟩ := H m hm K g hG
  set φ : Fin (m + 1) → E → ℝ := fun j => (K j).piecewise (φ' j) 0 with hφdef
  have hon : ∀ j, ∀ y ∈ K j, φ j y = φ' j y := fun j y hy => Set.piecewise_eq_of_mem _ _ _ hy
  have ht : (fun j => tiltD (g j) (φ j)) = fun j => tiltD (g j) (φ' j) := by
    funext j; exact tiltD_congr' (hG j).zero (hon j)
  refine ⟨φ, fun j => ?_, fun j y hy => Set.piecewise_eq_of_notMem _ _ _ hy, fun j => ?_,
    fun j => supLipLE_congr (hon j) (hb j), ?_, c, hc, ?_⟩
  · obtain ⟨S, Lc, -, -, -, hL', -⟩ := hb j
    exact measurable_piecewise_lip (hG j).compact.isClosed hL'
  · rw [← h0 j]
    exact setIntegral_congr_fun (hG j).compact.isClosed.measurableSet
      fun y hy => by simp only [hon j y hy]
  · rw [ht]; exact hmix
  · rw [ht]; exact hlow

/-- `ρ ‖L‖ ≤ D` when a ball of radius `ρ > 0` lies in `K` and `L K + t ⊆ D B`. -/
lemma rho_norm_le {L : E ≃L[ℝ] E} {t : E} {K : Set E} {D : ℝ}
    (hD : affE L t '' K ⊆ Metric.closedBall 0 D) {b : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : Metric.closedBall b ρ ⊆ K) : ρ * ‖(L : E →L[ℝ] E)‖ ≤ D := by
  have hD0 : 0 ≤ D := by
    have h := hD ⟨b, hB (Metric.mem_closedBall_self hρ.le), rfl⟩
    exact dist_nonneg.trans (Metric.mem_closedBall.1 h)
  have h : ‖(L : E →L[ℝ] E)‖ ≤ D / ρ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    have m1 : b + ρ • x ∈ K := hB (by simp [norm_smul, hx, abs_of_pos hρ])
    have m2 : b - ρ • x ∈ K := hB (by simp [norm_smul, hx, abs_of_pos hρ])
    have h1 := hD ⟨_, m1, rfl⟩
    have h2 := hD ⟨_, m2, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, affE_apply] at h1 h2
    have e : (L (b + ρ • x) + t) - (L (b - ρ • x) + t) = (2 * ρ) • L x := by
      rw [map_add, map_sub, map_smul, mul_smul, two_smul]; abel
    have h3 : ‖(2 * ρ) • L x‖ ≤ 2 * D := by
      rw [← e]; exact (norm_sub_le _ _).trans (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h3
    simp only [ContinuousLinearEquiv.coe_coe]
    rw [le_div_iff₀ hρ]
    nlinarith
  rw [le_div_iff₀ hρ] at h
  linarith

/-- **Corollary 114** (`jl:cor:density`) with Lipschitz corrections, given Tychonoff's fixed
point theorem (John's theorem is `John.johnThm`). For `d ≥ 1` and `A, Λ ≥ 0` there are `N` and
`ε_n → 0` such that for every convex body `K` and probability density `g` vanishing outside `K`
with `e^{-A} ≤ |K| g ≤ e^A` on `K` and `log g` Lipschitz on `K` with constant `Λ / diam K`, and
every `n = m + 1 ≥ N`, there is a measurable `φ`, zero off `K`, with `sup_K |φ| ≤ ε_n`,
Lipschitz on `K` with a constant `Lc` such that `ρ Lc ≤ d ε_n` for every closed ball of radius
`ρ` in `K`, and with `∫ φ g = 0`, such that `n` independent random vectors with density
`g e^φ / ∫ g e^φ`, conditioned on their sum being `n m_g`, form an `n`-complete mix of `g`. -/
theorem cor114_lip (hS : Thm113B.TychonoffFP.{u}) (hd : 0 < Module.finrank ℝ E) {A Λ : ℝ}
    (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) :
    ∃ N : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (K : Set E) (g : E → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      Measurable g → (∀ y ∉ K, g y = 0) → ∫ y, g y = 1 →
      (∀ y ∈ K, exp (-A) ≤ volume.real K * g y) → (∀ y ∈ K, volume.real K * g y ≤ exp A) →
      (∀ x ∈ K, ∀ y ∈ K, |log (g x) - log (g y)| ≤ Λ / Metric.diam K * dist x y) →
      ∀ m : ℕ, N ≤ m + 1 → ∃ φ : E → ℝ, Measurable φ ∧ (∀ y ∉ K, φ y = 0) ∧
        (∀ y ∈ K, |φ y| ≤ ε (m + 1)) ∧
        (∃ Lc : ℝ, 0 ≤ Lc ∧ (∀ x ∈ K, ∀ y ∈ K, |φ x - φ y| ≤ Lc * dist x y) ∧
          ∀ (b : E) (ρ : ℝ), Metric.closedBall b ρ ⊆ K →
            ρ * Lc ≤ (Module.finrank ℝ E : ℝ) * ε (m + 1)) ∧
        ∫ y in K, φ y * g y = 0 ∧
        IsCompleteMix (m + 1) (densMeas g)
          (condMeas (lebT m (((m + 1 : ℕ) : ℝ) • meanD g)) fun _ => tiltD g φ) := by
  classical
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd1 : (1 : ℝ) ≤ d := by
    have : 1 ≤ Module.finrank ℝ E := hd
    exact Nat.one_le_cast.2 this
  obtain ⟨N, ε, hε, H⟩ := Thm113B.thm113Sym (E := E) hS A (Λ / 2) 1 (2 * d) hA (by positivity)
    one_pos (by linarith)
  refine ⟨N, ε, hε, fun K g hKc hKconv hKi hgm hz hi hlow hup hlip m hm => ?_⟩
  obtain ⟨L, t, hB, hD⟩ := John.johnThm E K hKc hKconv hKi
  obtain ⟨x0, hx0⟩ := hKi
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx0)
  have hdiam : 2 * ‖(L.symm : E →L[ℝ] E)‖ ≤ Metric.diam K :=
    norm_symm_le_diam hKc.isBounded hB
  have hLpos : 0 < ‖(L.symm : E →L[ℝ] E)‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have : Subsingleton E := by
      refine ⟨fun x y => ?_⟩
      have hx : x = L ((L.symm : E →L[ℝ] E) x) := by simp
      have hy : y = L ((L.symm : E →L[ℝ] E) y) := by simp
      rw [hx, hy, h0]; rfl
    have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := E)
    omega
  have hdpos : 0 < Metric.diam K := by linarith
  have hGK : InG A (Λ / Metric.diam K) (δ / 2) (Metric.diam K) K g :=
    ⟨hKc, hKconv, ⟨x0, (Metric.closedBall_subset_ball (by linarith)).trans hδK⟩,
      fun x hx y hy => Metric.dist_le_diam_of_mem hKc.isBounded hx hy, hgm, hz, hi, hlow, hup,
      hlip⟩
  have hG' : InG A (Λ / 2) 1 (2 * d) (affE L t '' K) (pushD L t g) := by
    refine hGK.push (by positivity) L t ⟨0, hB⟩ (fun x hx y hy => ?_) ?_
    · have h1 := hD hx
      have h2 := hD hy
      rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
      calc dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
        _ ≤ 2 * d := by linarith
    · calc Λ / Metric.diam K * ‖(L.symm : E →L[ℝ] E)‖
          ≤ Λ / Metric.diam K * (Metric.diam K / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Λ / 2 := by field_simp
  obtain ⟨φ', hφ0, hφb, hmix⟩ := H m hm _ _ hG'
  rw [meanD_pushD hGK] at hmix
  have hε0 : 0 ≤ ε (m + 1) := supLipLE_nonneg hφb
  obtain ⟨S, Lc, hS0, hL0, hS, hL, hSL⟩ := hφb
  set n : ℝ := ((m + 1 : ℕ) : ℝ)
  set Φ := MeasurableEquiv.piCongrRight fun _ : Fin (m + 1) => affE L.symm (-L.symm t)
  set φ1 : E → ℝ := fun y => φ' (L y + t) with hφ1
  set φ : E → ℝ := K.piecewise φ1 0 with hφdef
  have hTK : ∀ y ∈ K, L y + t ∈ affE L t '' K := fun y hy => ⟨y, hy, rfl⟩
  have hon : ∀ y ∈ K, φ y = φ1 y := fun y hy => Set.piecewise_eq_of_mem _ _ _ hy
  have hlip1 : ∀ x ∈ K, ∀ y ∈ K, |φ1 x - φ1 y| ≤ (‖(L : E →L[ℝ] E)‖ * Lc) * dist x y := by
    intro x hx y hy
    refine (hL _ (hTK x hx) _ (hTK y hy)).trans ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
    calc Lc * ‖L (x - y)‖ ≤ Lc * (‖(L : E →L[ℝ] E)‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left ((L : E →L[ℝ] E).le_opNorm _) hL0
      _ = ‖(L : E →L[ℝ] E)‖ * Lc * ‖x - y‖ := by ring
  have hφe : tiltD g φ = tiltD g φ1 := tiltD_congr' hz hon
  refine ⟨φ, measurable_piecewise_lip hKc.isClosed hlip1,
    fun y hy => Set.piecewise_eq_of_notMem _ _ _ hy, fun y hy => ?_,
    ⟨‖(L : E →L[ℝ] E)‖ * Lc, by positivity, fun x hx y hy => ?_, fun b ρ hbρ => ?_⟩, ?_, ?_⟩
  · rw [hon y hy]; exact (hS _ (hTK y hy)).trans (by linarith)
  · rw [hon x hx, hon y hy]; exact hlip1 x hx y hy
  · rcases le_or_gt ρ 0 with hρ | hρ
    · have : ρ * (‖(L : E →L[ℝ] E)‖ * Lc) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hρ (by positivity)
      have : 0 ≤ d * ε (m + 1) := by positivity
      linarith
    · have h1 := rho_norm_le hD hρ hbρ
      have h2 : Lc ≤ ε (m + 1) := by linarith
      calc ρ * (‖(L : E →L[ℝ] E)‖ * Lc) = (ρ * ‖(L : E →L[ℝ] E)‖) * Lc := by ring
        _ ≤ d * Lc := mul_le_mul_of_nonneg_right h1 hL0
        _ ≤ d * ε (m + 1) := mul_le_mul_of_nonneg_left h2 (by linarith)
  · -- `∫_K φ g = ∫_{L K + t} φ' g' = 0`
    have e1 : ∫ y in K, φ y * g y = ∫ y, g y • φ' (L y + t) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ K
        · simp only [hon y hy, hφ1, smul_eq_mul, mul_comm]
        · simp [hz y hy]
      · intro y hy; simp [hz y hy]
    have e2 : ∫ y in affE L t '' K, φ' y * pushD L t g y = ∫ y, pushD L t g y • φ' y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp only [smul_eq_mul, mul_comm]
      · intro y hy; simp [hG'.zero y hy]
    rw [e1, ← integral_pushD, ← e2, hφ0]
  have hsum : L.symm (n • (L (meanD g) + t)) + n • -L.symm t = n • meanD g := by
    rw [map_smul, map_add, ContinuousLinearEquiv.symm_apply_apply, smul_add, smul_neg,
      add_neg_cancel_right]
  have hP : condMeas (lebT m (n • meanD g)) (fun _ => tiltD g φ1) =
      (condMeas (lebT m (n • (L (meanD g) + t))) fun _ => tiltD (pushD L t g) φ').map Φ := by
    rw [condMeas_map, lebT_map_aff, hsum, condMeas_smul_measure _ _
      (pow_ne_zero _ (ENNReal.ofReal_pos.2 (inv_pos.2 (jac_pos _))).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      ← condMeas_smul _ _ (fun _ => (jac L)⁻¹) (fun _ => inv_ne_zero (jac_pos L).ne')]
    congr 1
    funext j y
    have : (affE L.symm (-L.symm t)).symm y = L y + t := by
      simp [affE_symm_apply, map_add]
    rw [this, tiltD_pushD']
  rw [hφe, hP]
  have hprob : IsProbabilityMeasure
      (condMeas (lebT m (n • (L (meanD g) + t))) fun _ => tiltD (pushD L t g) φ') := hmix.1
  refine ⟨inferInstance, ⟨n • meanD g, ?_⟩, fun j => ?_⟩
  · rw [← hP]; exact ae_condMeas (ae_sum_lebT m _)
  · rw [Measure.map_map (measurable_pi_apply j) Φ.measurable]
    have : (fun x : Fin (m + 1) → E => x j) ∘ Φ =
        affE L.symm (-L.symm t) ∘ fun x => x j := rfl
    rw [this, ← Measure.map_map (affE _ _).measurable (measurable_pi_apply j),
      hmix.2.2 j, densMeas_map, pushD_symm]

/-- **Corollary 114**, last sentence: under its hypotheses `g` is `n`-completely mixable for
every `n ≥ N` (Tychonoff's fixed point theorem as the only hypothesis). -/
theorem cor114_cm (hS : Thm113B.TychonoffFP.{u}) (hd : 0 < Module.finrank ℝ E) {A Λ : ℝ}
    (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) :
    ∃ N : ℕ, ∀ (K : Set E) (g : E → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      Measurable g → (∀ y ∉ K, g y = 0) → ∫ y, g y = 1 →
      (∀ y ∈ K, exp (-A) ≤ volume.real K * g y) → (∀ y ∈ K, volume.real K * g y ≤ exp A) →
      (∀ x ∈ K, ∀ y ∈ K, |log (g x) - log (g y)| ≤ Λ / Metric.diam K * dist x y) →
      ∀ n : ℕ, N ≤ n → CompletelyMixable n (densMeas g) := by
  obtain ⟨N, ε, -, H⟩ := cor114_lip hS hd hA hΛ
  refine ⟨N + 1, fun K g hKc hKconv hKi hgm hz hi hlow hup hlip n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨φ, -, -, -, -, -, h⟩ :=
    H K g hKc hKconv hKi hgm hz hi hlow hup hlip m (by omega)
  exact ⟨_, h⟩

/-- **Corollary 115** (`jl:cor:weights`) with Lipschitz corrections, given Tychonoff's fixed
point theorem. Let `κ ≥ 1`. There are `N` and `ε_n → 0` (depending only on `d, A, L, r, R, κ`)
such that for `n = m + 1 ≥ N`, `(K_j, g_j) ∈ 𝒢_d(A, L, r, R)` and invertible linear maps `M_j`
with `‖M_j‖, ‖M_j⁻¹‖ ≤ κ`, there are measurable `φ_j`, zero off `K_j`, with `∫ φ_j g_j = 0` and
`sup_{K_j} |φ_j| + Lip_{K_j}(φ_j) ≤ ε_n`, such that the conditioned product of the densities
`g_j e^{φ_j} / ∫ g_j e^{φ_j}` on `{x : ∑ M_j x_j = s}`, `s = ∑ M_j m_{g_j}`, is a probability
measure with marginals `g_j` and `∑ M_j x_j = s` almost surely. -/
theorem cor115_lip (hS : Thm113B.TychonoffFP.{u}) {A Lg r R κ : ℝ} (hA : 0 ≤ A) (hLg : 0 ≤ Lg)
    (hr : 0 < r) (hrR : r ≤ R) (hκ : 1 ≤ κ) :
    ∃ N : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ m : ℕ, N ≤ m + 1 → ∀ (K : Fin (m + 1) → Set E) (g : Fin (m + 1) → E → ℝ),
      (∀ j, InG A Lg r R (K j) (g j)) → ∀ M : Fin (m + 1) → E ≃L[ℝ] E,
      (∀ j, ‖(M j : E →L[ℝ] E)‖ ≤ κ) → (∀ j, ‖((M j).symm : E →L[ℝ] E)‖ ≤ κ) →
      ∃ φ : Fin (m + 1) → E → ℝ, (∀ j, Measurable (φ j)) ∧ (∀ j, ∀ y ∉ K j, φ j y = 0) ∧
        (∀ j, ∫ y in K j, φ j y * g j y = 0) ∧ (∀ j, SupLipLE (K j) (φ j) (ε (m + 1))) ∧
        IsProbabilityMeasure (condMeas ((lebT m (∑ j, M j (meanD (g j)))).map
          (MeasurableEquiv.piCongrRight fun j => affE (M j).symm 0))
          fun j => tiltD (g j) (φ j)) ∧
        (∀ j, (condMeas ((lebT m (∑ j, M j (meanD (g j)))).map
          (MeasurableEquiv.piCongrRight fun j => affE (M j).symm 0))
          fun j => tiltD (g j) (φ j)).map (fun x => x j) = densMeas (g j)) ∧
        ∀ᵐ x ∂(condMeas ((lebT m (∑ j, M j (meanD (g j)))).map
          (MeasurableEquiv.piCongrRight fun j => affE (M j).symm 0))
          fun j => tiltD (g j) (φ j)), ∑ j, M j (x j) = ∑ j, M j (meanD (g j)) := by
  classical
  have hκ0 : 0 < κ := by linarith
  obtain ⟨N, ε, hε, H⟩ := Thm113B.thm113 (E := E) hS A (κ * Lg) (r / κ) (κ * R) hA
    (by positivity) (by positivity)
    (by
      calc r / κ ≤ r := div_le_self hr.le hκ
        _ ≤ R := hrR
        _ ≤ κ * R := le_mul_of_one_le_left (hr.le.trans hrR) hκ)
  refine ⟨N, fun n => κ * ε n, by simpa using hε.const_mul κ,
    fun m hm K g hG M hM hMi => ?_⟩
  set K' : Fin (m + 1) → Set E := fun j => affE (M j) 0 '' K j
  set g' : Fin (m + 1) → E → ℝ := fun j => pushD (M j) 0 (g j)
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
  obtain ⟨φ', hφ0, hφb, hmix, -⟩ := H m hm K' g' hG'
  have hs : ∑ j, meanD (g' j) = ∑ j, M j (meanD (g j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [meanD_pushD (hG j), add_zero]
  rw [hs] at hmix
  set Φ := MeasurableEquiv.piCongrRight fun j => affE (M j).symm 0
  set s := ∑ j, M j (meanD (g j))
  set φ1 : Fin (m + 1) → E → ℝ := fun j y => φ' j (M j y) with hφ1
  set φ : Fin (m + 1) → E → ℝ := fun j => (K j).piecewise (φ1 j) 0 with hφdef
  have hMK : ∀ j, ∀ v ∈ K j, M j v ∈ K' j := fun j v hv => ⟨v, hv, by simp⟩
  have hon : ∀ j, ∀ y ∈ K j, φ j y = φ1 j y := fun j y hy => Set.piecewise_eq_of_mem _ _ _ hy
  have hb1 : ∀ j, SupLipLE (K j) (φ1 j) (κ * ε (m + 1)) := by
    intro j
    obtain ⟨S, Lc, hS0, hL0, hS, hL, hSL⟩ := hφb j
    refine ⟨S, κ * Lc, hS0, by positivity, fun v hv => hS _ (hMK j v hv),
      fun v hv w hw => ?_, ?_⟩
    · refine (hL _ (hMK j v hv) _ (hMK j w hw)).trans ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      calc Lc * ‖M j (v - w)‖ ≤ Lc * (κ * ‖v - w‖) :=
            mul_le_mul_of_nonneg_left (((M j : E →L[ℝ] E).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _))) hL0
        _ = κ * Lc * ‖v - w‖ := by ring
    · have h1 : S ≤ κ * S := le_mul_of_one_le_left hS0 hκ
      have h2 : κ * (S + Lc) ≤ κ * ε (m + 1) := mul_le_mul_of_nonneg_left hSL hκ0.le
      linarith
  have ht : (fun j => tiltD (g j) (φ j)) = fun j => tiltD (g j) (φ1 j) := by
    funext j; exact tiltD_congr' (hG j).zero (hon j)
  refine ⟨φ, fun j => ?_, fun j y hy => Set.piecewise_eq_of_notMem _ _ _ hy, fun j => ?_,
    fun j => supLipLE_congr (hon j) (hb1 j), ?_⟩
  · obtain ⟨S, Lc, -, -, -, hL', -⟩ := hb1 j
    exact measurable_piecewise_lip (hG j).compact.isClosed hL'
  · have e1 : ∫ y in K j, φ j y * g j y = ∫ y, g j y • φ' j (M j y + 0) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ K j
        · simp only [hon j y hy, hφ1, smul_eq_mul, mul_comm, add_zero]
        · simp [(hG j).zero y hy]
      · intro y hy; simp [(hG j).zero y hy]
    have e2 : ∫ y in K' j, φ' j y * g' j y = ∫ y, g' j y • φ' j y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp only [smul_eq_mul, mul_comm]
      · intro y hy; simp [(hG' j).zero y hy]
    rw [e1, ← integral_pushD, ← e2, hφ0 j]
  rw [ht]
  have hP : condMeas ((lebT m s).map Φ) (fun j => tiltD (g j) (φ1 j)) =
      (condMeas (lebT m s) fun j => tiltD (g' j) (φ' j)).map Φ := by
    rw [condMeas_map, ← condMeas_smul _ _ (fun j => (jac (M j))⁻¹)
      (fun j => inv_ne_zero (jac_pos (M j)).ne')]
    congr 1
    funext j y
    simp only [g', affE_symm_apply, ContinuousLinearEquiv.symm_symm, sub_zero]
    rw [tiltD_pushD]
  rw [hP]
  have hprob : IsProbabilityMeasure (condMeas (lebT m s) fun j => tiltD (g' j) (φ' j)) := hmix.1
  refine ⟨inferInstance, fun j => ?_, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply j) Φ.measurable]
    have : (fun x : Fin (m + 1) → E => x j) ∘ Φ = affE (M j).symm 0 ∘ fun x => x j := rfl
    rw [this, ← Measure.map_map (affE (M j).symm 0).measurable (measurable_pi_apply j),
      hmix.2.2 j, densMeas_map]
    congr 1
    simpa using pushD_symm (M j) 0 (g j)
  · rw [ae_map_iff Φ.measurable.aemeasurable]
    · refine (ae_condMeas (ae_sum_lebT m s)).mono fun x hx => ?_
      show ∑ j, M j ((M j).symm (x j) + 0) = s
      simp [hx]
    · exact (isClosed_eq (continuous_finsetSum _ fun j _ =>
        (M j).continuous.comp (continuous_apply j)) continuous_const).measurableSet

/-- **Proposition 117(b) for the joint mixes of Theorem 113** (`jl:prop:mask`), with Tychonoff's
fixed point theorem as the only hypothesis: for `(K_j, g_j) ∈ 𝒢_d(A, L, r, R)` and
`n = m + 1 ≥ N`, the conditioned product `β` of Theorem 113 satisfies, for all `x, x'` with equal
sums and `δ = x' - x`, `TV(x + Y, x' + Y) ≤ ½ (e^{(L + ε_n) ‖δ‖₁} - 1) + ½ ∑ⱼ (tⱼ(δⱼ) + tⱼ(-δⱼ))`,
with corrections `φ_j` of `sup |φ_j| + Lip(φ_j) ≤ ε_n`. -/
theorem prop117_lip (hS : Thm113B.TychonoffFP.{u}) {A L r R : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hr : 0 < r) (hrR : r ≤ R) :
    ∃ N : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ m : ℕ, N ≤ m + 1 → ∀ (K : Fin (m + 1) → Set E) (g : Fin (m + 1) → E → ℝ),
      (∀ j, InG A L r R (K j) (g j)) →
      ∃ φ : Fin (m + 1) → E → ℝ, (∀ j, SupLipLE (K j) (φ j) (ε (m + 1))) ∧
        IsJointMix (fun j => densMeas (g j))
          (condMeas (lebT m (∑ j, meanD (g j))) fun j => tiltD (g j) (φ j)) ∧
        ∀ x x' : Fin (m + 1) → E, ∑ i, x i = ∑ i, x' i →
          tv ((condMeas (lebT m (∑ j, meanD (g j))) fun j => tiltD (g j) (φ j)).map (x + ·))
            ((condMeas (lebT m (∑ j, meanD (g j))) fun j => tiltD (g j) (φ j)).map (x' + ·)) ≤
          (1 / 2) * (Real.exp ((L + ε (m + 1)) * ∑ i, ‖(x' - x) i‖) - 1) +
            (1 / 2) * ∑ j, (tdens (K j) (g j) ((x' - x) j) + tdens (K j) (g j) (-(x' - x) j)) :=
  prop117_thm113 (Thm113B.thm113 hS) hA hL hr hrR

end Mixes.Thm113Lip
