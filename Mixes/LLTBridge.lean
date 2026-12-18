import Mixes.LLTB

/-!
# Bridges for Lemma 103 (class `H(K, A)`) and Lemma 112 (the paper's constants)

* Lemma 103 (`lg:lem:llt`) for the class `H(K, A)` of the paper: `HKA K A` is the set of
  probability densities `h` with mean `0` and `e^{-A} u ≤ h ≤ e^{A} u`, `u = 1_K / |K|`.
  `HKA_inH` puts it in `LLT.InH`; `hatC_HKA_le` and `gap_HKA` give the uniform Fourier gap;
  `lemma103_eps_HKA` and `lemma103_delta_HKA` are the two statements of the lemma.
* Lemma 112 (`jl:lem:llt`): `varF_ge_sigP` is `Σ_h ≥ σ I` with the paper's
  `σ = e^{-A'} (r/R)^d r² / (d + 2)`, `lemma112_cov` adds `Σ_h ≤ R² I`; `llt_eps_m` and
  `llt_delta_m` restate `Thm113.llt_eps`, `Thm113.llt_delta` with `m ≥ 2` factors indexed by `m`.

Fourier convention: Mathlib's `𝓕 f ξ = ∫ e^{-2πi⟪x, ξ⟫} f x dx` (`LLT.hatC`); the paper's
`ĥ(ξ)` is `LLT.hatC h ((2π)⁻¹ ξ)` (see `gap_HKA_paper`). The covariance forms `LLT.quadF` and
`Thm113.varF` do not involve the convention.
-/

open MeasureTheory Real Filter Topology RealInnerProductSpace Metric
open scoped FourierTransform

set_option linter.unusedSectionVars false

noncomputable section

namespace Mixes.LLTBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section BallVar

/-- `∫_{B_ρ} |z|² dz = d |B_ρ| ρ² / (d + 2)`. -/
lemma integral_ball_norm_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ z in closedBall (0 : E) ρ, ‖z‖ ^ 2 =
      (Module.finrank ℝ E : ℝ) *
        (Thm113.vB E ρ * (ρ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2))) := by
  set d := Module.finrank ℝ E with hd
  have h1 : ∫ z in closedBall (0 : E) ρ, ‖z‖ ^ 2 =
      ∫ z : E, (Set.Iic ρ).indicator (fun t : ℝ => t ^ 2) ‖z‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1; funext z
    by_cases hz : ‖z‖ ≤ ρ
    · rw [Set.indicator_of_mem (by simpa using hz), Set.indicator_of_mem (by simpa using hz)]
    · rw [Set.indicator_of_notMem (by simpa using hz),
        Set.indicator_of_notMem (by simpa using hz)]
  rcases Nat.eq_zero_or_pos d with hd0 | hdp
  · have : Subsingleton E := Module.finrank_zero_iff.1 hd0
    have hz : (fun z : E => (Set.Iic ρ).indicator (fun t : ℝ => t ^ 2) ‖z‖) = fun _ => 0 := by
      funext z
      rw [Subsingleton.elim z 0, norm_zero]
      by_cases h0 : (0 : ℝ) ∈ Set.Iic ρ
      · rw [Set.indicator_of_mem h0]; norm_num
      · rw [Set.indicator_of_notMem h0]
    rw [h1, hz, integral_zero, hd0]; simp
  have : Nontrivial E := Module.finrank_pos_iff.1 hdp
  rw [h1, integral_fun_norm_addHaar volume, Thm113.vB,
    Measure.addHaar_real_closedBall volume 0 hρ]
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • (Set.Iic ρ).indicator (fun t : ℝ => t ^ 2) y
      = ρ ^ (d + 2) / ((d : ℝ) + 2) := by
    have : (fun y : ℝ => y ^ (d - 1) • (Set.Iic ρ).indicator (fun t : ℝ => t ^ 2) y) =
        (Set.Iic ρ).indicator (fun y => y ^ (d + 1)) := by
      funext y
      by_cases hy : y ∈ Set.Iic ρ
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, smul_eq_mul, ← pow_add]
        congr 1; omega
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero]
    rw [this, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hρ, integral_pow]
    push_cast
    rw [zero_pow (by omega)]
    ring_nf
  rw [← hd, h2, nsmul_eq_mul, smul_eq_mul]
  have : (d : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Integrals over a centred ball are invariant under linear isometries. -/
lemma integral_ball_isometry (T : E ≃ₗᵢ[ℝ] E) (g : E → ℝ) (ρ : ℝ) :
    ∫ z in closedBall (0 : E) ρ, g (T z) = ∫ z in closedBall (0 : E) ρ, g z := by
  rw [← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall]
  have := (T.measurePreserving).integral_comp T.toHomeomorph.measurableEmbedding
    ((closedBall (0 : E) ρ).indicator g)
  rw [← this]
  congr 1; funext z
  by_cases hz : z ∈ closedBall (0 : E) ρ
  · have hTz : T z ∈ closedBall (0 : E) ρ := by simpa using hz
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hTz]
  · have hTz : T z ∉ closedBall (0 : E) ρ := by simpa using hz
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hTz]

/-- Rotation invariance: `∫_{B_ρ} ⟪z, v⟫²` depends only on `|v|`. -/
lemma integral_ball_inner_sq_eq (ρ : ℝ) {v w : E} (h : ‖v‖ = ‖w‖) :
    ∫ z in closedBall (0 : E) ρ, ⟪z, v⟫ ^ 2 = ∫ z in closedBall (0 : E) ρ, ⟪z, w⟫ ^ 2 := by
  set T : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (v - w))ᗮ
  have hT : T v = w := Submodule.reflection_sub h
  rw [← integral_ball_isometry T (fun z => ⟪z, w⟫ ^ 2) ρ]
  congr 1; funext z
  rw [← hT, LinearIsometryEquiv.inner_map_map]

/-- **A coordinate of `U(B_ρ)` has variance `ρ²/(d+2)`**:
`∫_{B_ρ} ⟪z, ξ⟫² dz = |B_ρ| ρ² / (d + 2) · |ξ|²`. -/
theorem integral_ball_inner_sq {ρ : ℝ} (hρ : 0 ≤ ρ) (ξ : E) :
    ∫ z in closedBall (0 : E) ρ, ⟪z, ξ⟫ ^ 2 =
      Thm113.vB E ρ * (ρ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) * ‖ξ‖ ^ 2 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have : Nontrivial E := nontrivial_of_ne ξ 0 hξ
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  set b := stdOrthonormalBasis ℝ E
  set e := b ⟨0, hd⟩
  have hint : ∀ v : E, IntegrableOn (fun z => ⟪z, v⟫ ^ 2) (closedBall (0 : E) ρ) := fun v =>
    (by fun_prop : Continuous fun z : E => ⟪z, v⟫ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hsum : ∑ i, ∫ z in closedBall (0 : E) ρ, ⟪z, b i⟫ ^ 2 =
      ∫ z in closedBall (0 : E) ρ, ‖z‖ ^ 2 := by
    rw [← integral_finsetSum _ (fun i _ => hint (b i))]
    congr 1; funext z; exact b.sum_sq_inner_left z
  have hall : ∀ i, ∫ z in closedBall (0 : E) ρ, ⟪z, b i⟫ ^ 2 =
      ∫ z in closedBall (0 : E) ρ, ⟪z, e⟫ ^ 2 := fun i =>
    integral_ball_inner_sq_eq ρ (by rw [b.orthonormal.1 i, b.orthonormal.1 _])
  rw [Finset.sum_congr rfl (fun i _ => hall i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, integral_ball_norm_sq hρ] at hsum
  have hd' : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hIe := mul_left_cancel₀ hd' hsum
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hu : ‖‖ξ‖⁻¹ • ξ‖ = ‖e‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, b.orthonormal.1]
  calc ∫ z in closedBall (0 : E) ρ, ⟪z, ξ⟫ ^ 2
      = ∫ z in closedBall (0 : E) ρ, ‖ξ‖ ^ 2 * ⟪z, ‖ξ‖⁻¹ • ξ⟫ ^ 2 := by
        congr 1; funext z
        rw [inner_smul_right]
        field_simp
    _ = _ := by rw [integral_const_mul, integral_ball_inner_sq_eq ρ hu, hIe]; ring

/-- Translation of a ball integral to the centred ball. -/
lemma integral_ball_translate (b : E) (ρ : ℝ) (g : E → ℝ) :
    ∫ y in closedBall b ρ, g (y - b) = ∫ z in closedBall (0 : E) ρ, g z := by
  rw [← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall,
    ← integral_sub_right_eq_self ((closedBall (0 : E) ρ).indicator g) b]
  congr 1; funext y
  by_cases hy : y ∈ closedBall b ρ
  · have : y - b ∈ closedBall (0 : E) ρ := by simpa [dist_eq_norm] using hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem this]
  · have : y - b ∉ closedBall (0 : E) ρ := by simpa [dist_eq_norm] using hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem this]

/-- The second moment of `U(B(b, ρ))` about any point `c` in a direction `ξ` is at least
the variance `ρ²/(d+2) |ξ|²`. -/
theorem integral_ball_inner_sub_sq_ge (b c ξ : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Thm113.vB E ρ * (ρ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) * ‖ξ‖ ^ 2 ≤
      ∫ y in closedBall b ρ, ⟪y - c, ξ⟫ ^ 2 := by
  set t := ⟪b - c, ξ⟫
  have e1 : ∫ y in closedBall b ρ, ⟪y - c, ξ⟫ ^ 2 =
      ∫ z in closedBall (0 : E) ρ, (⟪z, ξ⟫ + t) ^ 2 := by
    rw [← integral_ball_translate b ρ (fun z => (⟪z, ξ⟫ + t) ^ 2)]
    congr 1; funext y
    simp only [t]
    rw [← inner_add_left, sub_add_sub_cancel]
  have hodd : ∫ z in closedBall (0 : E) ρ, ⟪z, ξ⟫ = 0 := by
    have := integral_ball_isometry (LinearIsometryEquiv.neg ℝ (E := E)) (fun z => ⟪z, ξ⟫) ρ
    simp only [LinearIsometryEquiv.coe_neg, inner_neg_left, integral_neg] at this
    linarith
  have ic : ∀ f : E → ℝ, Continuous f → IntegrableOn f (closedBall (0 : E) ρ) := fun f hf =>
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have e2 : ∫ z in closedBall (0 : E) ρ, (⟪z, ξ⟫ + t) ^ 2 =
      (∫ z in closedBall (0 : E) ρ, ⟪z, ξ⟫ ^ 2) + 2 * t * (∫ z in closedBall (0 : E) ρ, ⟪z, ξ⟫)
        + volume.real (closedBall (0 : E) ρ) * t ^ 2 := by
    have : (fun z : E => (⟪z, ξ⟫ + t) ^ 2) =
        fun z => (⟪z, ξ⟫ ^ 2 + 2 * t * ⟪z, ξ⟫) + t ^ 2 := by funext z; ring
    have i1 := ic (fun z => ⟪z, ξ⟫ ^ 2) (by fun_prop)
    have i2 := ic (fun z => 2 * t * ⟪z, ξ⟫) (by fun_prop)
    have i3 := ic (fun _ => t ^ 2) (by fun_prop)
    have i12 : IntegrableOn (fun z => ⟪z, ξ⟫ ^ 2 + 2 * t * ⟪z, ξ⟫) (closedBall (0 : E) ρ) :=
      i1.add i2
    rw [this, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      setIntegral_const, smul_eq_mul]
  rw [e1, e2, hodd, integral_ball_inner_sq hρ]
  have : 0 ≤ volume.real (closedBall (0 : E) ρ) * t ^ 2 := by positivity
  linarith

end BallVar

section Lemma112Cov

variable {A r R : ℝ} {K : Set E} {h : E → ℝ}

variable (E) in
/-- The paper's covariance constant of Lemma 112: `σ = e^{-A} (r/R)^d r² / (d + 2)`. -/
def sigP (A r R : ℝ) : ℝ :=
  exp (-A) * (r / R) ^ Module.finrank ℝ E * (r ^ 2 / ((Module.finrank ℝ E : ℝ) + 2))

lemma sigP_pos (hr : 0 < r) (hR : 0 < R) : 0 < sigP E A r R := by unfold sigP; positivity

lemma vB_eq (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Thm113.vB E ρ = ρ ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) :=
  Measure.addHaar_real_closedBall volume 0 hρ

/-- **Lemma 112, covariance bound with the paper's constant**: for `h` in the class of
Lemma 112 (`Thm113.InH A r R K h`: `K` contains a ball of radius `r`, has diameter at most
`R`, and `e^{-A} ≤ |K| h ≤ e^{A}` on `K`), `Σ_h(ξ) ≥ e^{-A} (r/R)^d r²/(d+2) |ξ|²`. -/
theorem varF_ge_sigP (hH : Thm113.InH A r R K h) (hr : 0 < r) (ξ : E) :
    sigP E A r R * ‖ξ‖ ^ 2 ≤ Thm113.varF h ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hH.varF_nonneg hr.le]
  obtain ⟨b, hb⟩ := hH.ball
  have hK := hH.volPos hr.le
  have hKR := hH.vol_le hr.le
  have hVr := Thm113.vB_pos (E := E) hr
  have hrR : r ≤ R := by
    have hbK : b ∈ K := hb (mem_closedBall_self hr.le)
    have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    set e : E := (r / ‖ξ‖) • ξ
    have he : ‖e‖ = r := by
      simp only [e, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos hr]
      field_simp
    have hy : b + e ∈ K := hb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, he])
    have := hH.diam _ hy b hbK
    rwa [dist_eq_norm, add_sub_cancel_left, he] at this
  have hR : 0 < R := hr.trans_le hrR
  have hVR := Thm113.vB_pos (E := E) hR
  set m := Large.meanD h
  set B := closedBall b r
  have i1 := hH.integrable_sq hr.le ξ
  have hlow : ∀ y ∈ B, exp (-A) / volume.real K * ⟪y - m, ξ⟫ ^ 2 ≤ h y * ⟪y - m, ξ⟫ ^ 2 := by
    intro y hy
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ hK, mul_comm]
    exact hH.low y (hb hy)
  have i2 : IntegrableOn (fun y => exp (-A) / volume.real K * ⟪y - m, ξ⟫ ^ 2) B :=
    (by fun_prop : Continuous fun y : E => exp (-A) / volume.real K * ⟪y - m, ξ⟫ ^ 2
      ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hB1 : volume.real (ball (0 : E) 1) ≠ 0 := by
    have := vB_eq (E := E) 1 zero_le_one
    rw [one_pow, one_mul] at this
    rw [← this]; exact (Thm113.vB_pos (E := E) one_pos).ne'
  have hratio : sigP E A r R ≤ exp (-A) / volume.real K * (Thm113.vB E r *
      (r ^ 2 / ((Module.finrank ℝ E : ℝ) + 2))) := by
    have hq : (r / R) ^ Module.finrank ℝ E = Thm113.vB E r / Thm113.vB E R := by
      rw [vB_eq r hr.le, vB_eq R hR.le, div_pow, mul_div_mul_right _ _ hB1]
    rw [sigP, hq]
    have h3 : exp (-A) / Thm113.vB E R ≤ exp (-A) / volume.real K :=
      div_le_div_of_nonneg_left (exp_pos _).le hK hKR
    calc exp (-A) * (Thm113.vB E r / Thm113.vB E R) * (r ^ 2 / ((Module.finrank ℝ E : ℝ) + 2))
        = exp (-A) / Thm113.vB E R *
            (Thm113.vB E r * (r ^ 2 / ((Module.finrank ℝ E : ℝ) + 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  calc sigP E A r R * ‖ξ‖ ^ 2
      ≤ exp (-A) / volume.real K * (Thm113.vB E r *
          (r ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) * ‖ξ‖ ^ 2) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    _ ≤ exp (-A) / volume.real K * ∫ y in B, ⟪y - m, ξ⟫ ^ 2 :=
        mul_le_mul_of_nonneg_left (integral_ball_inner_sub_sq_ge b m ξ hr.le) (by positivity)
    _ = ∫ y in B, exp (-A) / volume.real K * ⟪y - m, ξ⟫ ^ 2 := (integral_const_mul _ _).symm
    _ ≤ ∫ y in B, h y * ⟪y - m, ξ⟫ ^ 2 :=
        setIntegral_mono_on i2 i1.integrableOn measurableSet_closedBall hlow
    _ ≤ Thm113.varF h ξ :=
        setIntegral_le_integral i1
          (Eventually.of_forall fun y => mul_nonneg (hH.nonneg hr.le y) (sq_nonneg _))

/-- **Lemma 112, covariance bounds** `σ I ≤ Σ_h ≤ R² I` with the paper's
`σ = e^{-A} (r/R)^d r²/(d+2)`, for `h` in the class of Lemma 112 (whose `R` bounds the
diameter of `K`). -/
theorem lemma112_cov (hH : Thm113.InH A r R K h) (hr : 0 < r) (ξ : E) :
    sigP E A r R * ‖ξ‖ ^ 2 ≤ Thm113.varF h ξ ∧ Thm113.varF h ξ ≤ R ^ 2 * ‖ξ‖ ^ 2 :=
  ⟨varF_ge_sigP hH hr ξ, hH.varF_le hr.le ξ⟩

end Lemma112Cov

section HKA

variable {K : Set E} {A : ℝ} {h : E → ℝ}

/-- The uniform density `u = 1_K / |K|`. -/
def uK (K : Set E) : E → ℝ := K.indicator fun _ => (volume.real K)⁻¹

/-- A convex body: compact, convex, with nonempty interior. -/
structure CBody (K : Set E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  int_ne : (interior K).Nonempty

/-- The class `H(K, A)` of Lemma 103: measurable probability densities `h` with mean `0` and
`e^{-A} u ≤ h ≤ e^{A} u` (everywhere, so `h = 0` outside `K`). -/
structure IsHKA (K : Set E) (A : ℝ) (h : E → ℝ) : Prop where
  meas : Measurable h
  int1 : ∫ x, h x = 1
  mean : ∫ x, h x • x = 0
  low : ∀ x, exp (-A) * uK K x ≤ h x
  up : ∀ x, h x ≤ exp A * uK K x

/-- The set `H(K, A)`. -/
def HKA (K : Set E) (A : ℝ) : Set (E → ℝ) := {h | IsHKA K A h}

/-- `R_K = max_K |x|`. -/
def RK (K : Set E) : ℝ := sSup ((fun x : E => ‖x‖) '' K)

/-- `σ_u`: the smallest eigenvalue of `Σ_u`, as `inf_{|ξ| = 1} ξᵀ Σ_u ξ` (`0` if `d = 0`). -/
def sigU (K : Set E) : ℝ := sInf (LLT.quadF (uK K) '' sphere (0 : E) 1)

lemma CBody.meas (hK : CBody K) : MeasurableSet K := hK.compact.isClosed.measurableSet

lemma CBody.fin (hK : CBody K) : volume K ≠ ⊤ := hK.compact.measure_lt_top.ne

lemma CBody.ball (hK : CBody K) : ∃ b : E, ∃ ρ > 0, closedBall b ρ ⊆ K := by
  obtain ⟨x, hx⟩ := hK.int_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  exact ⟨x, ε / 2, by positivity, (closedBall_subset_ball (half_lt_self hε)).trans
    (hball.trans interior_subset)⟩

lemma CBody.vol_pos (hK : CBody K) : 0 < volume.real K := by
  obtain ⟨b, ρ, hρ, hb⟩ := hK.ball
  calc 0 < Thm113.vB E ρ := Thm113.vB_pos hρ
    _ = volume.real (closedBall b ρ) := (Thm113.vB_center b ρ).symm
    _ ≤ volume.real K := measureReal_mono hb hK.fin

lemma uK_of_mem {x : E} (hx : x ∈ K) : uK K x = (volume.real K)⁻¹ :=
  Set.indicator_of_mem hx _

lemma uK_of_not_mem {x : E} (hx : x ∉ K) : uK K x = 0 := Set.indicator_of_notMem hx _

lemma uK_nonneg (x : E) : 0 ≤ uK K x := by
  by_cases hx : x ∈ K
  · rw [uK_of_mem hx]; exact inv_nonneg.2 measureReal_nonneg
  · rw [uK_of_not_mem hx]

lemma uK_le (x : E) : uK K x ≤ (volume.real K)⁻¹ := by
  by_cases hx : x ∈ K
  · rw [uK_of_mem hx]
  · rw [uK_of_not_mem hx]; exact inv_nonneg.2 measureReal_nonneg

lemma measurable_uK (hK : CBody K) : Measurable (uK K) := measurable_const.indicator hK.meas

lemma integrable_uK (hK : CBody K) : Integrable (uK K) :=
  (integrableOn_const hK.fin).integrable_indicator hK.meas

lemma integral_uK (hK : CBody K) : ∫ x, uK K x = 1 := by
  rw [uK, integral_indicator hK.meas, setIntegral_const, smul_eq_mul,
    mul_inv_cancel₀ hK.vol_pos.ne']

lemma norm_le_RK (hK : IsCompact K) {x : E} (hx : x ∈ K) : ‖x‖ ≤ RK K :=
  le_csSup (hK.image continuous_norm).bddAbove (Set.mem_image_of_mem _ hx)

lemma RK_nonneg (K : Set E) : 0 ≤ RK K :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x)

lemma sq_mul_uK_eq (ξ : E) : (fun x => ⟪x, ξ⟫ ^ 2 * uK K x) =
    K.indicator fun x => ⟪x, ξ⟫ ^ 2 * (volume.real K)⁻¹ := by
  funext x
  by_cases hx : x ∈ K
  · rw [uK_of_mem hx, Set.indicator_of_mem hx]
  · rw [uK_of_not_mem hx, Set.indicator_of_notMem hx, mul_zero]

lemma integrable_sq_mul_uK (hK : CBody K) (ξ : E) :
    Integrable fun x => ⟪x, ξ⟫ ^ 2 * uK K x := by
  rw [sq_mul_uK_eq]
  exact ((by fun_prop : Continuous fun x : E => ⟪x, ξ⟫ ^ 2 * (volume.real K)⁻¹
    ).continuousOn.integrableOn_compact hK.compact).integrable_indicator hK.meas

lemma quadF_uK_eq (hK : CBody K) (ξ : E) :
    LLT.quadF (uK K) ξ = (volume.real K)⁻¹ * ∫ x in K, ⟪x, ξ⟫ ^ 2 := by
  unfold LLT.quadF
  rw [sq_mul_uK_eq, integral_indicator hK.meas, integral_mul_const, mul_comm]

lemma IsHKA.nonneg (hh : IsHKA K A h) (x : E) : 0 ≤ h x :=
  (mul_nonneg (exp_pos _).le (uK_nonneg x)).trans (hh.low x)

lemma IsHKA.zero (hh : IsHKA K A h) {x : E} (hx : x ∉ K) : h x = 0 :=
  le_antisymm (by simpa [uK_of_not_mem hx] using hh.up x) (hh.nonneg x)

lemma IsHKA.integrable (hh : IsHKA K A h) : Integrable h := by
  by_contra hc
  have := integral_undef hc
  rw [hh.int1] at this
  exact one_ne_zero this

lemma IsHKA.integrable_sq (hK : CBody K) (hh : IsHKA K A h) (ξ : E) :
    Integrable fun x => ⟪x, ξ⟫ ^ 2 * h x := by
  refine Integrable.mono' ((integrable_sq_mul_uK hK ξ).const_mul (exp A))
    (((by fun_prop : Continuous fun x : E => ⟪x, ξ⟫ ^ 2).measurable.mul
      hh.meas).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hh.nonneg x))]
  calc ⟪x, ξ⟫ ^ 2 * h x ≤ ⟪x, ξ⟫ ^ 2 * (exp A * uK K x) :=
        mul_le_mul_of_nonneg_left (hh.up x) (sq_nonneg _)
    _ = exp A * (⟪x, ξ⟫ ^ 2 * uK K x) := by ring

/-- `Σ_h ≥ e^{-A} Σ_u` (as quadratic forms) on `H(K, A)`. -/
theorem quadF_HKA_ge (hK : CBody K) (hh : IsHKA K A h) (ξ : E) :
    exp (-A) * LLT.quadF (uK K) ξ ≤ LLT.quadF h ξ := by
  unfold LLT.quadF
  rw [← integral_const_mul]
  refine integral_mono ((integrable_sq_mul_uK hK ξ).const_mul _) (hh.integrable_sq hK ξ)
    fun x => ?_
  calc exp (-A) * (⟪x, ξ⟫ ^ 2 * uK K x) = ⟪x, ξ⟫ ^ 2 * (exp (-A) * uK K x) := by ring
    _ ≤ ⟪x, ξ⟫ ^ 2 * h x := mul_le_mul_of_nonneg_left (hh.low x) (sq_nonneg _)

/-- `Σ_u ≥ |B_ρ| ρ² / ((d + 2) |K|) · I` when `K` contains a ball of radius `ρ`. -/
theorem quadF_uK_ge_ball (hK : CBody K) {b : E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : closedBall b ρ ⊆ K) (ξ : E) :
    Thm113.vB E ρ * (ρ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) / volume.real K * ‖ξ‖ ^ 2 ≤
      LLT.quadF (uK K) ξ := by
  rw [quadF_uK_eq hK]
  have h1 := integral_ball_inner_sub_sq_ge b 0 ξ hρ
  simp only [sub_zero] at h1
  have h2 : ∫ y in closedBall b ρ, ⟪y, ξ⟫ ^ 2 ≤ ∫ y in K, ⟪y, ξ⟫ ^ 2 :=
    setIntegral_mono_set ((by fun_prop : Continuous fun y : E => ⟪y, ξ⟫ ^ 2
      ).continuousOn.integrableOn_compact hK.compact) (ae_of_all _ fun y => sq_nonneg _)
      (ae_of_all _ fun x (hx : x ∈ closedBall b ρ) => hb hx)
  calc _ = (volume.real K)⁻¹ *
        (Thm113.vB E ρ * (ρ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) * ‖ξ‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 measureReal_nonneg)

lemma quadF_uK_nonneg (ξ : E) : 0 ≤ LLT.quadF (uK K) ξ :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg _) (uK_nonneg x)

/-- `Σ_u ≥ σ_u I`. -/
lemma quadF_uK_ge_sigU (ξ : E) : sigU K * ‖ξ‖ ^ 2 ≤ LLT.quadF (uK K) ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [quadF_uK_nonneg]
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  set e := ‖ξ‖⁻¹ • ξ with he_def
  have he : e ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h1 : sigU K ≤ LLT.quadF (uK K) e :=
    csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact quadF_uK_nonneg y⟩ (Set.mem_image_of_mem _ he)
  have h2 : LLT.quadF (uK K) ξ = ‖ξ‖ ^ 2 * LLT.quadF (uK K) e := by
    rw [he_def, LLT.quadF_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
  calc sigU K * ‖ξ‖ ^ 2 ≤ LLT.quadF (uK K) e * ‖ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = LLT.quadF (uK K) ξ := by rw [h2]; ring

/-- The explicit lower bound `σ_u ≥ |B_ρ| ρ² / ((d + 2) |K|)` (for `d ≥ 1`). -/
lemma sigU_ge (hd : 0 < Module.finrank ℝ E) (hK : CBody K) {b : E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : closedBall b ρ ⊆ K) :
    Thm113.vB E ρ * (ρ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) / volume.real K ≤ sigU K := by
  have : Nontrivial E := Module.finrank_pos_iff.1 hd
  refine le_csInf ((NormedSpace.sphere_nonempty.2 zero_le_one).image _) ?_
  rintro _ ⟨e, he, rfl⟩
  have := quadF_uK_ge_ball hK hρ hb e
  rwa [mem_sphere_zero_iff_norm.1 he, one_pow, mul_one] at this

/-- `σ_u > 0` for a convex body in dimension `d ≥ 1`. -/
theorem sigU_pos (hd : 0 < Module.finrank ℝ E) (hK : CBody K) : 0 < sigU K := by
  obtain ⟨b, ρ, hρ, hb⟩ := hK.ball
  refine lt_of_lt_of_le ?_ (sigU_ge hd hK hρ.le hb)
  have := Thm113.vB_pos (E := E) hρ
  have := hK.vol_pos
  positivity

lemma inH_of_HKA (hK : CBody K) (hh : IsHKA K A h) {R σ₀ : ℝ} (hR : RK K ≤ R)
    (hσ : ∀ ξ, σ₀ * ‖ξ‖ ^ 2 ≤ LLT.quadF (uK K) ξ) :
    LLT.InH (exp A / volume.real K) R (exp (-A) * σ₀) h where
  meas := hh.meas
  nonneg := hh.nonneg
  le x := (hh.up x).trans (by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (uK_le x) (exp_pos _).le)
  supp x hx := hh.zero fun hxK => by linarith [norm_le_RK hK.compact hxK]
  int1 := hh.int1
  mean := hh.mean
  var ξ := by
    calc exp (-A) * σ₀ * ‖ξ‖ ^ 2 = exp (-A) * (σ₀ * ‖ξ‖ ^ 2) := by ring
      _ ≤ exp (-A) * LLT.quadF (uK K) ξ := mul_le_mul_of_nonneg_left (hσ ξ) (exp_pos _).le
      _ ≤ LLT.quadF h ξ := quadF_HKA_ge hK hh ξ

/-- **Lemma 103, the class**: every `h ∈ H(K, A)` lies in `LLT.InH M R σ` with
`M = e^{A}/|K|`, `R = R_K = max_K |x|` and `σ = e^{-A} σ_u` (`σ_u > 0` by `sigU_pos`). -/
theorem HKA_inH (hK : CBody K) (hh : h ∈ HKA K A) :
    LLT.InH (exp A / volume.real K) (RK K) (exp (-A) * sigU K) h :=
  inH_of_HKA hK hh le_rfl quadF_uK_ge_sigU

/-- The edge case `A = 0`: `H(K, 0) ⊆ {u}`. -/
theorem HKA_zero (hh : h ∈ HKA K 0) : h = uK K :=
  funext fun x => le_antisymm (by simpa using (hh : IsHKA K 0 h).up x)
    (by simpa using (hh : IsHKA K 0 h).low x)

/-- `u ∈ H(K, A)` for `A ≥ 0` when the centroid of `K` is `0` (so `H(K, A)` is nonempty). -/
theorem uK_mem_HKA (hK : CBody K) (hc : ∫ x in K, x = 0) (hA : 0 ≤ A) : uK K ∈ HKA K A := by
  refine ⟨measurable_uK hK, integral_uK hK, ?_, fun x => ?_, fun x => ?_⟩
  · have : (fun x => uK K x • x) = K.indicator fun x => (volume.real K)⁻¹ • x := by
      funext x
      by_cases hx : x ∈ K
      · rw [uK_of_mem hx, Set.indicator_of_mem hx]
      · rw [uK_of_not_mem hx, Set.indicator_of_notMem hx, zero_smul]
    rw [this, integral_indicator hK.meas, integral_smul, hc, smul_zero]
  · exact mul_le_of_le_one_left (uK_nonneg x)
      ((exp_le_exp.2 (by linarith : -A ≤ 0)).trans_eq exp_zero)
  · exact le_mul_of_one_le_left (uK_nonneg x) (one_le_exp hA)

lemma hatC_eq_ft (g : E → ℝ) (ξ : E) : LLT.hatC g ξ = Thm113.ft g ξ :=
  (Thm113.ft_eq_fourier g ξ).symm

/-- **The Fourier bound of Lemma 103**: `|ĥ(ξ)| ≤ 1 - e^{-A} (1 - |û(ξ)|)` for `h ∈ H(K, A)`
(at every point, so in either Fourier convention). -/
theorem hatC_HKA_le (hK : CBody K) (hh : h ∈ HKA K A) (ξ : E) :
    ‖LLT.hatC h ξ‖ ≤ 1 - exp (-A) * (1 - ‖LLT.hatC (uK K) ξ‖) := by
  have hh' : IsHKA K A h := hh
  rw [hatC_eq_ft, hatC_eq_ft]
  have := LLTB.ft_mix_le hh'.integrable (integrable_uK hK) (exp_pos (-A)).le hh'.low hh'.int1
    (integral_uK hK) ξ
  linarith

/-- The gap of `û`: `sup_{|ξ| ≥ r} |û(ξ)| < 1` for every `r > 0` (through the ball component of
`U(K)`, `Thm113.InH.norm_ft_le` and `Thm113.ballInt_gap`). -/
theorem uK_gap (hK : CBody K) :
    ∀ r > 0, ∃ q < 1, ∀ ξ : E, r ≤ ‖ξ‖ → ‖LLT.hatC (uK K) ξ‖ ≤ q := by
  intro r hr
  obtain ⟨b, ρ, hρ, hb⟩ := hK.ball
  set D := 2 * RK K + 1
  have hD : 0 < D := by have := RK_nonneg K; linarith
  have hvK := hK.vol_pos
  have hH : Thm113.InH 0 ρ D K (uK K) := by
    refine ⟨hK.compact, hK.convex, ⟨b, hb⟩, fun x hx y hy => ?_, measurable_uK hK,
      fun y hy => uK_of_not_mem hy, integral_uK hK, fun y hy => ?_, fun y hy => ?_⟩
    · have := norm_le_RK hK.compact hx
      have := norm_le_RK hK.compact hy
      calc dist x y ≤ ‖x‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ D := by simp only [D]; linarith
    · rw [uK_of_mem hy, mul_inv_cancel₀ hvK.ne', neg_zero, exp_zero]
    · rw [uK_of_mem hy, mul_inv_cancel₀ hvK.ne', exp_zero]
  obtain ⟨qB, hqB, hgap⟩ := Thm113.ballInt_gap (E := E) hρ hr
  have hV := Thm113.vB_pos (E := E) hρ
  have hα : 0 < Thm113.alph E 0 ρ D := by
    unfold Thm113.alph
    have := Thm113.vB_pos (E := E) hD
    positivity
  refine ⟨1 - Thm113.alph E 0 ρ D + Thm113.alph E 0 ρ D * qB, by nlinarith, fun ξ hξ => ?_⟩
  have h1 := hH.norm_ft_le hρ ξ
  have h2 : ‖Thm113.ballInt E ρ ξ‖ / Thm113.vB E ρ ≤ qB := by
    rw [div_le_iff₀ hV]; exact hgap ξ hξ
  rw [hatC_eq_ft]
  nlinarith

/-- **The uniform Fourier gap on `H(K, A)`** (Mathlib's convention): for every `r > 0` there is
`q < 1` with `|ĥ(ξ)| ≤ q` for all `h ∈ H(K, A)` and `|ξ| ≥ r`. -/
theorem gap_HKA (hK : CBody K) (A : ℝ) :
    ∀ r > 0, ∃ q < 1, ∀ h ∈ HKA K A, ∀ ξ : E, r ≤ ‖ξ‖ → ‖LLT.hatC h ξ‖ ≤ q := by
  intro r hr
  obtain ⟨qu, hqu, hu⟩ := uK_gap hK r hr
  have he := exp_pos (-A)
  refine ⟨1 - exp (-A) * (1 - qu), by nlinarith, fun h hh ξ hξ => ?_⟩
  have := hatC_HKA_le hK hh ξ
  have := hu ξ hξ
  nlinarith

/-- The uniform Fourier gap in the paper's convention `ĥ(ξ) = ∫ h(y) e^{-i⟨ξ, y⟩} dy
= LLT.hatC h ((2π)⁻¹ ξ)`. -/
theorem gap_HKA_paper (hK : CBody K) (A : ℝ) :
    ∀ r > 0, ∃ q < 1, ∀ h ∈ HKA K A, ∀ ξ : E, r ≤ ‖ξ‖ →
      ‖LLT.hatC h ((2 * π)⁻¹ • ξ)‖ ≤ q := by
  intro r hr
  obtain ⟨q, hq, H⟩ := gap_HKA hK A ((2 * π)⁻¹ * r) (by positivity)
  refine ⟨q, hq, fun h hh ξ hξ => H h hh _ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hξ (by positivity)

lemma HKA_setup (hK : CBody K) (A : ℝ) : ∃ R σ : ℝ, 0 < R ∧ 0 < σ ∧
    ∀ h ∈ HKA K A, LLT.InH (exp A / volume.real K) R σ h := by
  obtain ⟨b, ρ, hρ, hb⟩ := hK.ball
  refine ⟨RK K + 1, exp (-A) * (Thm113.vB E ρ * (ρ ^ 2 / ((Module.finrank ℝ E : ℝ) + 2)) /
    volume.real K), by linarith [RK_nonneg K], ?_,
    fun h hh => inH_of_HKA hK hh (by linarith) (quadF_uK_ge_ball hK hρ.le hb)⟩
  have := Thm113.vB_pos (E := E) hρ
  have := hK.vol_pos
  positivity

/-- **Lemma 103** (`lg:lem:llt`), first statement, for the class `H(K, A)`: there is a
sequence `ε_m → 0` with `|m^{d/2} h^{*m}(√m x) - φ_h(x)| ≤ ε_m` for all `m ≥ 2`,
`h ∈ H(K, A)` and `x`; so `sup_{h ∈ H} sup_x |m^{d/2} h^{*m}(√m x) - φ_h(x)| → 0`.
Here `φ_h = LLT.gaussD h` is the centred normal density with covariance `Σ_h`. -/
theorem lemma103_eps_HKA (hK : CBody K) (A : ℝ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m : ℕ, 2 ≤ m → ∀ h ∈ HKA K A, ∀ x : E,
      |Real.sqrt m ^ Module.finrank ℝ E * LLT.convPow h m (Real.sqrt m • x) -
        LLT.gaussD h x| ≤ ε m := by
  obtain ⟨R, σ, hR, hσ, hH⟩ := HKA_setup hK A
  obtain ⟨q, hq1, hq⟩ := gap_HKA hK A (LLT.r0 R σ) (LLT.r0_pos hR hσ)
  have hM : 0 ≤ exp A / volume.real K := by have := hK.vol_pos; positivity
  refine ⟨fun m => LLT.epsB E (exp A / volume.real K) R σ (max q 0) (m - 2),
    (LLT.tendsto_epsB (E := E) hM hσ hR (le_max_right _ _) (max_lt hq1 one_pos)).comp
      (tendsto_sub_atTop_nat 2), fun m hm h hh x => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have := LLT.llt_bound (hH h hh) hR hσ (le_max_right q 0)
    (fun ξ hξ => (hq h hh ξ hξ).trans (le_max_left _ _)) k x
  simp only [Nat.add_sub_cancel]
  push_cast
  exact this

/-- **Lemma 103**, first statement, in the form `∀ ε > 0, ∃ N, ∀ m ≥ N`. -/
theorem lemma103_eps_HKA' (hK : CBody K) (A : ℝ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ h ∈ HKA K A, ∀ x : E,
      |Real.sqrt m ^ Module.finrank ℝ E * LLT.convPow h m (Real.sqrt m • x) -
        LLT.gaussD h x| ≤ ε := by
  obtain ⟨R, σ, hR, hσ, hH⟩ := HKA_setup hK A
  exact LLT.lemma103_eps hR hσ hH (gap_HKA hK A)

/-- **Lemma 103** (`lg:lem:llt`), second statement, for the class `H(K, A)`: for every `ρ`,
`δ_m(ρ) = sup {|h^{*m}(y)/h^{*m}(y') - 1| : h ∈ H(K, A), |y|, |y'| ≤ ρ} → 0`, in the form
`∀ ε > 0, ∃ N, ∀ m ≥ N`; also `h^{*m} > 0` on the ball of radius `ρ` for `m ≥ N`. -/
theorem lemma103_delta_HKA (hK : CBody K) (A ρ : ℝ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m, N ≤ m → ∀ h ∈ HKA K A, ∀ y y' : E, ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      0 < LLT.convPow h m y ∧ |LLT.convPow h m y / LLT.convPow h m y' - 1| ≤ ε := by
  obtain ⟨R, σ, hR, hσ, hH⟩ := HKA_setup hK A
  exact LLT.lemma103_delta hR hσ hH (gap_HKA hK A) ρ

end HKA

section Restate

variable {A r R : ℝ}

/-- The convolution `h_1 * ⋯ * h_m` of `m ≥ 1` densities indexed by `Fin m` (`0` for `m = 0`, a
convention; the statements below use `m ≥ 2`). -/
def convM : (m : ℕ) → (Fin m → E → ℝ) → E → ℝ
  | 0, _ => fun _ => 0
  | k + 1, hs => Thm113.convF k hs

/-- **Lemma 112, first statement**, with `m ≥ 2` factors indexed by `m`: there is `ε_m → 0`
(depending on `E, A, r, R` only) with `|m^{d/2} f(μ + √m x) - φ_{V/m}(x)| ≤ ε_m` for
`f = h_1 * ⋯ * h_m`, `h_k` in the class of Lemma 112, `μ = Σ m_{h_k}`, `V = Σ Σ_{h_k}`. -/
theorem llt_eps_m (hr : 0 < r) (hrR : r ≤ R) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m, 2 ≤ m → ∀ (Ks : Fin m → Set E)
      (hs : Fin m → E → ℝ), (∀ k, Thm113.InH A r R (Ks k) (hs k)) → ∀ x : E,
      ‖(((m : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          convM m hs (Thm113.muF hs + Real.sqrt m • x) -
        Thm113.phiV (fun η => Thm113.Qf hs η / m) x‖ ≤ ε m := by
  obtain ⟨ε, hε, H⟩ := Thm113.llt_eps (E := E) (A := A) hr hrR
  refine ⟨fun m => ε (m - 2), hε.comp (tendsto_sub_atTop_nat 2),
    fun m hm Ks hs hH x => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact H k Ks hs hH x

/-- **Lemma 112, second statement**, with `m ≥ 2` factors indexed by `m`: for every `ρ` there
are `N` and `δ_m → 0` with `f(y') > 0` and `|f(y)/f(y') - 1| ≤ δ_m` for `m ≥ N` and
`|y - μ|, |y' - μ| ≤ ρ`. -/
theorem llt_delta_m (hr : 0 < r) (hrR : r ≤ R) (ρ : ℝ) :
    ∃ (N : ℕ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧ ∀ m, N ≤ m → ∀ (Ks : Fin m → Set E)
      (hs : Fin m → E → ℝ), (∀ k, Thm113.InH A r R (Ks k) (hs k)) → ∀ y y' : E,
      ‖y - Thm113.muF hs‖ ≤ ρ → ‖y' - Thm113.muF hs‖ ≤ ρ →
      0 < convM m hs y' ∧ |convM m hs y / convM m hs y' - 1| ≤ δ m := by
  obtain ⟨N, δ, hδ, H⟩ := Thm113.llt_delta (E := E) (A := A) hr hrR ρ
  refine ⟨N + 2, fun m => δ (m - 2), hδ.comp (tendsto_sub_atTop_nat 2),
    fun m hm Ks hs hH y y' hy hy' => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact H k (by omega) Ks hs hH y y' hy hy'

end Restate

end Mixes.LLTBridge
