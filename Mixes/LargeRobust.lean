import Mixes.LLTB
import Mixes.Robust

/-!
# Theorem 104 (`lg:thm:large`) completed: the form, the decay and robustness

`LLTB.thm104T` proves the existence part of Theorem 104 (uniformly over a class of bodies),
with Schauder's fixed point theorem as the hypothesis `LLTB.SchauderFPT`. This file adds the
three claims of the theorem that were not stated there.

* `fix_of_body`, `cm_of_body_mix`, `mix_eta` (the complete mix exposed): the fixed point `ψ`
  of `Ψ` on the shrunk set `𝒞_η = {|ψ| ≤ η, Lip ψ ≤ η}` (`CsetR`), the density `h = h_ψ`
  (`LLTB.Hd`) and the conditioned product `β_h = LLT.condMeas h (n - 2)` on `n`-tuples with
  sum `0`, an `n`-complete mix of `U(K)`.
* `condMeas_permInvariant`: `β_h` is invariant under the permutations of the coordinates;
  `condMeas_ge_leb`: `β_h ≥ ((min_K h)^n / h^{*n}(0)) λ` on all of `𝒯_n(K)`, where
  `λ = Room.lebTuples` is the Lebesgue measure on `𝒯_n(K)` through the first `n - 1`
  coordinates.
* `thm104_decay` (the form and the decay): for a convex body with centroid `0` there are `N`
  and `η_n → 0` such that for `n ≥ N` the density `h = e^{ψ_n + ℓ_n} u` (`ℓ_n` affine) gives an
  `n`-complete mix `β_h`, with `sup_K |ψ_n| + Lip(ψ_n) ≤ η_n`.
* `thm104_robust` (robustness): for every convex body there is `N` with `Robust.RobustlyCM m K`
  for every `m ≥ N` (`n = m + 1`); bodies not centred at `0` are translated by the centroid
  (`robustlyCM_translate`).

Differences from the paper. As in `LLTB`, the projection `P` onto the affine functions is
replaced by subtracting the value at `0`, so `ψ_n(0) = 0` instead of `Pψ_n = 0`; the affine part
is carried by the tilt `ℓ_n`. The decay is obtained by applying Schauder's theorem on `𝒞_η`
for every `η = 1/(k+1)` (the estimates of Lemma 103 map `𝒞_η` into itself for large `n`), and
`η_n` is assembled from these. The volume is the canonical volume of the inner product space.
-/

open MeasureTheory Real RealInnerProductSpace Filter Topology
open scoped BoundedContinuousFunction

set_option linter.unusedSectionVars false

noncomputable section

namespace Mixes.LargeRobust

universe u

open Mixes.LLTB

/-! ## The shrunk set `𝒞_η` and the fixed point -/

section Shrunk

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {v₀ v₁ R ρ σ : ℝ} {K : Set E}

/-- `𝒞_η`: the functions on `K` bounded by `η` and `η`-Lipschitz. -/
def CsetR (K : Set E) (η : ℝ) : Set (K →ᵇ ℝ) :=
  {ψ | (∀ p, |ψ p| ≤ η) ∧ ∀ p q, |ψ p - ψ q| ≤ η * dist p q}

lemma CsetR_subset {η : ℝ} (hη : η ≤ 1) : CsetR K η ⊆ Cset K := fun _ hψ =>
  ⟨fun p => (hψ.1 p).trans hη,
    fun p q => (hψ.2 p q).trans (mul_le_of_le_one_left dist_nonneg hη)⟩

lemma isClosed_CsetR (η : ℝ) : IsClosed (CsetR K η) := by
  have e : CsetR K η = (⋂ p, {ψ : K →ᵇ ℝ | |ψ p| ≤ η}) ∩
      ⋂ p, ⋂ q, {ψ : K →ᵇ ℝ | |ψ p - ψ q| ≤ η * dist p q} := by
    ext ψ; simp [CsetR]
  rw [e]
  exact (isClosed_iInter fun p => isClosed_le (continuous_eval_const p).abs
    continuous_const).inter (isClosed_iInter fun p => isClosed_iInter fun q => isClosed_le
      ((continuous_eval_const p).sub (continuous_eval_const q)).abs continuous_const)

lemma isCompact_CsetR [CompactSpace K] {η : ℝ} (hη : η ≤ 1) : IsCompact (CsetR K η) :=
  isCompact_Cset.of_isClosed_subset (isClosed_CsetR η) (CsetR_subset hη)

lemma convex_CsetR (η : ℝ) : Convex ℝ (CsetR K η) := by
  intro ψ hψ φ hφ a b ha hb hab
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul]
    calc |a * ψ p + b * φ p| ≤ a * |ψ p| + b * |φ p| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * η + b * η := by gcongr; exacts [hψ.1 p, hφ.1 p]
      _ = η := by rw [← add_mul, hab, one_mul]
  · simp only [add_apply, smul_apply, smul_eq_mul]
    calc |a * ψ p + b * φ p - (a * ψ q + b * φ q)|
        = |a * (ψ p - ψ q) + b * (φ p - φ q)| := by congr 1; ring
      _ ≤ a * |ψ p - ψ q| + b * |φ p - φ q| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (η * dist p q) + b * (η * dist p q) := by gcongr; exacts [hψ.2 p q, hφ.2 p q]
      _ = η * dist p q := by rw [← add_mul, hab, one_mul]

lemma zero_mem_CsetR {η : ℝ} (hη : 0 ≤ η) : (0 : K →ᵇ ℝ) ∈ CsetR K η :=
  ⟨fun p => by simpa using hη, fun p q => by simpa using mul_nonneg hη dist_nonneg⟩

lemma Fn_cont (hB : Body v₀ v₁ R ρ σ K) (hv₀ : 0 < v₀) (hρ : 0 < ρ) (j : ℕ) {c0 : ℝ}
    (hc0 : 0 < c0)
    (hlow : ∀ ψ ∈ Cset K, ∀ y : E, ‖y‖ ≤ R → c0 ≤ LLT.convPow (Hd K ψ) (j + 2) y)
    {ψ : K →ᵇ ℝ} (hψ : ψ ∈ Cset K) : Continuous (Fn K j ψ) := by
  have hnorm : ∀ p : K, ‖-(p : E)‖ ≤ R := fun p => by rw [norm_neg]; exact hB.bdd p p.2
  have hH := Hd_inH hB hv₀ hρ hψ
  have hc := (LLT.convPow_cont hH j).2
  exact continuous_const.sub ((hc.comp continuous_subtypeVal.neg).log fun p =>
    (hc0.trans_le (hlow ψ hψ _ (hnorm p))).ne')

/-- `Ψ` is continuous on `𝒞` (the argument of `LLTB.cm_of_body`, stated separately). -/
lemma psi_contOn [CompactSpace K] (hB : Body v₀ v₁ R ρ σ K) (hv₀ : 0 < v₀) (hρ : 0 < ρ)
    (hσ : 0 < σ) (j : ℕ) {c0 : ℝ} (hc0 : 0 < c0)
    (hlow : ∀ ψ ∈ Cset K, ∀ y : E, ‖y‖ ≤ R → c0 ≤ LLT.convPow (Hd K ψ) (j + 2) y) :
    ContinuousOn (PsiMap K j) (Cset K) := by
  have hR := hB.R_nonneg hρ
  have hnorm : ∀ p : K, ‖-(p : E)‖ ≤ R := fun p => by rw [norm_neg]; exact hB.bdd p p.2
  have h0R : ‖(0 : E)‖ ≤ R := by rw [norm_zero]; exact hR
  have hcont : ∀ ψ ∈ Cset K, Continuous (Fn K j ψ) := fun ψ hψ =>
    Fn_cont hB hv₀ hρ j hc0 hlow hψ
  rw [Metric.continuousOn_iff]
  intro ψ hψ e he
  obtain ⟨CH, hCH, hdiff⟩ := Hd_diff hB hv₀ hρ hσ hψ
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 2 * ((j + 2 + 1 : ℝ) * CH) / c0 := ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hLdef]; positivity
  refine ⟨e / (L + 1), by positivity, fun φ hφ hd => ?_⟩
  have hH := Hd_inH hB hv₀ hρ hψ
  have hH' := Hd_inH hB hv₀ hρ hφ
  have hcv := convPow_diff hH' hH (hdiff φ hφ) (j + 2)
  have hlog : ∀ y : E, ‖y‖ ≤ R → |log (LLT.convPow (Hd K φ) (j + 2) y) -
      log (LLT.convPow (Hd K ψ) (j + 2) y)| ≤ (j + 2 + 1 : ℝ) * (CH * dist φ ψ) / c0 :=
    fun y hy => by
    have a1 := hlow φ hφ y hy
    have a2 := hlow ψ hψ y hy
    refine (LLT.abs_log_sub_log_le (hc0.trans_le a1) (hc0.trans_le a2)).trans ?_
    have := hcv y
    push_cast at this
    exact div_le_div₀ (by positivity) this hc0 (le_min a1 a2)
  have hb : dist (PsiMap K j φ) (PsiMap K j ψ) ≤ L * dist φ ψ := by
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hL dist_nonneg)).2 fun p => ?_
    rw [PsiMap_apply (hcont φ hφ), PsiMap_apply (hcont ψ hψ), Fn, Fn, Real.dist_eq]
    have t1 := abs_le.1 (hlog 0 h0R)
    have t2 := abs_le.1 (hlog _ (hnorm p))
    have hLe : L * dist φ ψ = 2 * ((j + 2 + 1 : ℝ) * (CH * dist φ ψ) / c0) := by
      rw [hLdef]; ring
    rw [hLe, abs_le]
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  calc dist (PsiMap K j φ) (PsiMap K j ψ) ≤ L * dist φ ψ := hb
    _ ≤ L * (e / (L + 1)) := mul_le_mul_of_nonneg_left hd.le hL
    _ < e := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- **The fixed point on the shrunk set** (the variant of `LLTB.cm_of_body` that exposes the
fixed point): if `h_ψ^{*(j+2)} ≥ c₀ > 0` and `log h_ψ^{*(j+2)}` is `ε`-Lipschitz on the ball of
radius `R` for all `ψ ∈ 𝒞`, with `ε ≤ η ≤ 1` and `εR ≤ η`, then Schauder's theorem gives a fixed
point `ψ ∈ 𝒞_η` of `Ψ`. -/
theorem fix_of_body [CompactSpace K] (hS : SchauderFPT.{u}) (hB : Body v₀ v₁ R ρ σ K)
    (hv₀ : 0 < v₀) (hρ : 0 < ρ) (hσ : 0 < σ) (j : ℕ) {ε η c0 : ℝ} (hε0 : 0 ≤ ε)
    (hη1 : η ≤ 1) (hεη : ε ≤ η) (hεR : ε * R ≤ η) (hc0 : 0 < c0)
    (hlow : ∀ ψ ∈ Cset K, ∀ y : E, ‖y‖ ≤ R → c0 ≤ LLT.convPow (Hd K ψ) (j + 2) y)
    (hlip : ∀ ψ ∈ Cset K, ∀ y y' : E, ‖y‖ ≤ R → ‖y'‖ ≤ R →
      |log (LLT.convPow (Hd K ψ) (j + 2) y) - log (LLT.convPow (Hd K ψ) (j + 2) y')| ≤
        ε * ‖y - y'‖) :
    ∃ ψ ∈ CsetR K η, PsiMap K j ψ = ψ := by
  have hR := hB.R_nonneg hρ
  have hnorm : ∀ p : K, ‖-(p : E)‖ ≤ R := fun p => by rw [norm_neg]; exact hB.bdd p p.2
  have h0R : ‖(0 : E)‖ ≤ R := by rw [norm_zero]; exact hR
  have hcont : ∀ ψ ∈ Cset K, Continuous (Fn K j ψ) := fun ψ hψ =>
    Fn_cont hB hv₀ hρ j hc0 hlow hψ
  have hmaps : Set.MapsTo (PsiMap K j) (CsetR K η) (CsetR K η) := fun ψ hψR => by
    have hψ := CsetR_subset hη1 hψR
    refine ⟨fun p => ?_, fun p q => ?_⟩
    · rw [PsiMap_apply (hcont ψ hψ), Fn]
      refine (hlip ψ hψ 0 _ h0R (hnorm p)).trans ?_
      rw [zero_sub, norm_neg, norm_neg]
      calc ε * ‖(p : E)‖ ≤ ε * R := mul_le_mul_of_nonneg_left (hB.bdd p p.2) hε0
        _ ≤ η := hεR
    · rw [PsiMap_apply (hcont ψ hψ), PsiMap_apply (hcont ψ hψ), Fn, Fn]
      have := hlip ψ hψ _ _ (hnorm q) (hnorm p)
      rw [show log (LLT.convPow (Hd K ψ) (j + 2) 0) -
          log (LLT.convPow (Hd K ψ) (j + 2) (-(p : E))) -
          (log (LLT.convPow (Hd K ψ) (j + 2) 0) -
            log (LLT.convPow (Hd K ψ) (j + 2) (-(q : E)))) =
          log (LLT.convPow (Hd K ψ) (j + 2) (-(q : E))) -
            log (LLT.convPow (Hd K ψ) (j + 2) (-(p : E))) by ring]
      refine this.trans ?_
      rw [neg_sub_neg, ← dist_eq_norm, ← Subtype.dist_eq]
      exact mul_le_mul_of_nonneg_right hεη dist_nonneg
  obtain ⟨ψ, hψ, hfix⟩ := hS (K →ᵇ ℝ) (CsetR K η) (PsiMap K j) (isCompact_CsetR hη1)
    (convex_CsetR η) ⟨0, zero_mem_CsetR (hε0.trans hεη)⟩
    ((psi_contOn hB hv₀ hρ hσ j hc0 hlow).mono (CsetR_subset hη1)) hmaps
  exact ⟨ψ, hψ, hfix⟩

/-- The normalising constant `a` of the marginal of `β_h` at a fixed point. -/
def aFix (K : Set E) (j : ℕ) (ψ : K →ᵇ ℝ) : ℝ :=
  log (LLT.convPow (Hd K ψ) (j + 2) 0 / (Zt K ψ * LLT.convPow (Hd K ψ) (j + 3) 0))

/-- At a fixed point of `Ψ` the marginal density `h(p) h^{*(n-1)}(-p) / h^{*n}(0)` of `β_h`,
`h = h_ψ`, `n = j + 3`, is the exponential of an affine function on `K`. -/
lemma fix_marg [CompactSpace K] (hB : Body v₀ v₁ R ρ σ K) (hv₀ : 0 < v₀) (hρ : 0 < ρ) (j : ℕ)
    {c0 : ℝ} (hc0 : 0 < c0)
    (hlow : ∀ ψ ∈ Cset K, ∀ y : E, ‖y‖ ≤ R → c0 ≤ LLT.convPow (Hd K ψ) (j + 2) y)
    {ψ : K →ᵇ ℝ} (hψ : ψ ∈ Cset K) (hfix : PsiMap K j ψ = ψ)
    (hn0 : 0 < LLT.convPow (Hd K ψ) (j + 3) 0) :
    ∀ p ∈ K, Hd K ψ p * LLT.convPow (Hd K ψ) (j + 2) (-p) / LLT.convPow (Hd K ψ) (j + 3) 0 =
      exp (aFix K j ψ + ⟪tv K ψ, p⟫) := by
  intro p hp
  have hR := hB.R_nonneg hρ
  have h0R : ‖(0 : E)‖ ≤ R := by rw [norm_zero]; exact hR
  have hZ := Zt_pos hB hv₀ hρ hψ
  set c := LLT.convPow (Hd K ψ) (j + 2)
  have hc00 : 0 < c 0 := hc0.trans_le (hlow ψ hψ 0 h0R)
  have hcp : 0 < c (-p) := hc0.trans_le (hlow ψ hψ _ (by rw [norm_neg]; exact hB.bdd p hp))
  have hψp : ψ ⟨p, hp⟩ = log (c 0) - log (c (-p)) := by
    have := congrArg (fun f : K →ᵇ ℝ => f ⟨p, hp⟩) hfix
    rw [← this]; exact PsiMap_apply (Fn_cont hB hv₀ hρ j hc0 hlow hψ) _
  rw [aFix, exp_add, exp_log (div_pos hc00 (mul_pos hZ hn0)), Hd_eq, gE_of_mem hp, hψp,
    exp_sub, exp_log hc00, exp_log hcp]
  field_simp

end Shrunk

/-! ## The conditioned product `β_h`: complete mix, permutation invariance, lower bound -/

section CondMeas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma condMeas_isProb {M R σ : ℝ} {g : E → ℝ} (hh : LLT.InH M R σ g) (k : ℕ)
    (hZ : 0 < LLT.convPow g (k + 2) 0) : IsProbabilityMeasure (LLT.condMeas g k) := by
  have hZ' : ENNReal.ofReal (LLT.convPow g (k + 2) 0) ≠ 0 := by simpa using hZ
  constructor
  rw [LLT.condMeas, Measure.map_apply (LLT.measurable_emb k) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (LLT.measurable_wt hh k), LLT.lintegral_wt hh k,
    ENNReal.mul_inv_cancel hZ' ENNReal.ofReal_ne_top]

lemma condMeas_sum (g : E → ℝ) (k : ℕ) : ∀ᵐ x ∂(LLT.condMeas g k), ∑ j, x j = 0 := by
  rw [LLT.condMeas, ae_map_iff (LLT.measurable_emb k).aemeasurable
    (measurableSet_eq_fun (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
      measurable_const)]
  refine Eventually.of_forall fun x => ?_
  simp [LLT.emb, Fin.sum_univ_castSucc]

lemma condMeas_supp {M R σ : ℝ} {g : E → ℝ} (hh : LLT.InH M R σ g) {K : Set E}
    (hKm : MeasurableSet K) (hgK : ∀ p ∉ K, g p = 0) (k : ℕ) :
    ∀ᵐ x ∂(LLT.condMeas g k), ∀ j, x j ∈ K := by
  rw [LLT.condMeas, ae_map_iff (LLT.measurable_emb k).aemeasurable
    (by
      have := MeasurableSet.univ_pi (fun _ : Fin (k + 2) => hKm)
      convert this using 1
      ext y; simp : MeasurableSet {y : Fin (k + 2) → E | ∀ j, y j ∈ K})]
  rw [ae_withDensity_iff ((LLT.measurable_wt hh k).div_const _)]
  refine Eventually.of_forall fun x hx j => ?_
  have hw : LLT.wt g k x ≠ 0 := fun h => hx (by simp [h])
  simp only [LLT.wt, ne_eq, mul_eq_zero, not_or, ENNReal.ofReal_eq_zero, not_le] at hw
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [LLT.emb, Fin.snoc_last]
    by_contra hc
    have := hgK _ hc
    linarith [hw.2]
  · simp only [LLT.emb, Fin.snoc_castSucc]
    by_contra hc
    have := Finset.prod_eq_zero (f := fun i => g (x i)) (Finset.mem_univ i) (hgK _ hc)
    linarith [hw.1]

/-- **The conditioned product is a complete mix** (the form of `LLT.completelyMixable_of_marg`
that names the mix): if the marginal density of `β_g` (`n = k + 2`) is `e^{a + ⟪b, p⟫}` on `K`,
then `β_g = LLT.condMeas g k` is an `n`-complete mix of `U(K)`. -/
theorem condMeas_isCompleteMix {M R σ : ℝ} {g : E → ℝ} (hh : LLT.InH M R σ g) {K : Set E}
    (hKm : MeasurableSet K) {R' : ℝ} (hKb : ∀ p ∈ K, ‖p‖ ≤ R') (hpos : volume K ≠ 0)
    (hcen : ∫ p in K, p = 0) (hgK : ∀ p ∉ K, g p = 0) (k : ℕ)
    (hZ : 0 < LLT.convPow g (k + 2) 0) (a : ℝ) (b : E)
    (hmarg : ∀ p ∈ K, g p * LLT.convPow g (k + 1) (-p) / LLT.convPow g (k + 2) 0 =
      Real.exp (a + ⟪b, p⟫)) :
    IsCompleteMix (k + 2) (unifSet K) (LLT.condMeas g k) := by
  have := condMeas_isProb hh k hZ
  have hm : ∀ j, (LLT.condMeas g k).map (fun x => x j) =
      (volume.restrict K).withDensity fun p => ENNReal.ofReal (Real.exp (a + ⟪b, p⟫)) := by
    intro j
    rw [LLT.condMeas_marg hh k j, ← withDensity_indicator hKm]
    congr 1; funext p
    by_cases hp : p ∈ K
    · rw [Set.indicator_of_mem hp, ← hmarg p hp, ENNReal.ofReal_div_of_pos hZ]
    · rw [Set.indicator_of_notMem hp, hgK p hp, zero_mul, ENNReal.ofReal_zero,
        ENNReal.zero_div]
  exact (Large.lemma101 (by omega) hKm hKb hpos hcen a b (LLT.condMeas g k)
    (condMeas_sum g k) (condMeas_supp hh hKm hgK k) hm).2

lemma wt_eq_prod {g : E → ℝ} (hg : ∀ x, 0 ≤ g x) (k : ℕ) (x : Fin (k + 1) → E) :
    LLT.wt g k x = ENNReal.ofReal (∏ i, g (LLT.emb k x i)) := by
  rw [LLT.wt, Fin.prod_univ_castSucc (f := fun i => g (LLT.emb k x i)),
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hg _)]
  simp [LLT.emb]

lemma map_withDensity_of_mp {α : Type*} [MeasurableSpace α] {ν : Measure α} {T : α → α}
    (hT : MeasurePreserving T ν ν) {f : α → ENNReal} (hf : Measurable f)
    (hfT : ∀ x, f (T x) = f x) : (ν.withDensity f).map T = ν.withDensity f := by
  ext S hS
  rw [Measure.map_apply hT.measurable hS, withDensity_apply _ (hT.measurable hS),
    withDensity_apply _ hS, ← hT.setLIntegral_comp_preimage hS hf]
  simp_rw [hfT]

lemma condMeas_perm_of {M R σ : ℝ} {g : E → ℝ} (hh : LLT.InH M R σ g) {k : ℕ}
    (τ : Equiv.Perm (Fin (k + 2))) {T : (Fin (k + 1) → E) → (Fin (k + 1) → E)}
    (hT : MeasurePreserving T volume volume) (he : ∀ x, LLT.emb k (T x) = LLT.emb k x ∘ τ) :
    (LLT.condMeas g k).map (fun x => x ∘ τ) = LLT.condMeas g k := by
  have hw : ∀ x, LLT.wt g k (T x) = LLT.wt g k x := fun x => by
    rw [wt_eq_prod hh.nonneg, wt_eq_prod hh.nonneg, he]
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp τ (fun i => g (LLT.emb k x i))]
  rw [LLT.condMeas, Measure.map_map (Room.measurable_perm τ) (LLT.measurable_emb k)]
  have hc : (fun x => x ∘ τ) ∘ LLT.emb (E := E) k = LLT.emb k ∘ T :=
    funext fun x => (he x).symm
  rw [hc, ← Measure.map_map (LLT.measurable_emb k) hT.measurable,
    map_withDensity_of_mp hT ((LLT.measurable_wt hh k).div_const _) (fun x => by rw [hw])]

lemma emb_comp_swap {k : ℕ} (a b : Fin (k + 1)) (x : Fin (k + 1) → E) :
    LLT.emb k (x ∘ Equiv.swap a b) = LLT.emb k x ∘ Equiv.swap a.castSucc b.castSucc := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h1 : Equiv.swap a.castSucc b.castSucc (Fin.last (k + 1)) = Fin.last (k + 1) :=
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne'
    simp only [LLT.emb, Function.comp_apply, h1, Fin.snoc_last]
    rw [Equiv.sum_comp (Equiv.swap a b) x]
  · simp only [LLT.emb, Function.comp_apply, Fin.snoc_castSucc]
    rw [(Fin.castSucc_injective (k + 1)).swap_apply, Fin.snoc_castSucc]

lemma mp_comp_swap {k : ℕ} (a b : Fin (k + 1)) :
    MeasurePreserving (fun x : Fin (k + 1) → E => x ∘ Equiv.swap a b) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin (k + 1) => E) (Equiv.swap a b)
  convert h using 1
  funext x; ext j
  simp only [MeasurableEquiv.piCongrLeft]
  change _ = (Equiv.piCongrLeft (fun _ => E) (Equiv.swap a b)) x j
  rw [Equiv.piCongrLeft_apply, eqRec_eq_cast, cast_eq, Equiv.symm_swap]
  rfl

lemma emb_reflect0 {k : ℕ} (x : Fin (k + 1) → E) :
    LLT.emb k (Room.reflect0 x) = LLT.emb k x ∘ Equiv.swap 0 (Fin.last (k + 1)) := by
  have hs : ∑ i, Room.reflect0 x i = -x 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Room.reflect0, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [Fin.sum_univ_succ (f := x)]; abel
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [LLT.emb, Fin.snoc_last, Function.comp_apply, Equiv.swap_apply_right, hs, neg_neg]
    rw [show (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) from Fin.castSucc_zero.symm,
      Fin.snoc_castSucc]
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp only [LLT.emb, Function.comp_apply, Fin.castSucc_zero, Equiv.swap_apply_left]
      rw [show (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) from Fin.castSucc_zero.symm,
        Fin.snoc_castSucc, Fin.snoc_last]
      simp [Room.reflect0]
    · have h1 : Equiv.swap (0 : Fin (k + 2)) (Fin.last (k + 1)) l.succ.castSucc =
          l.succ.castSucc := Equiv.swap_apply_of_ne_of_ne
            (by rw [Ne, Fin.ext_iff]; simp) (Fin.castSucc_lt_last _).ne
      simp only [LLT.emb, Function.comp_apply, h1, Fin.snoc_castSucc]
      simp [Room.reflect0, Fin.tail]

/-- **Permutation invariance of `β_h`**: the conditioned product is invariant under the
permutations of the coordinates (generated by the swaps of the first `n - 1` coordinates and
the swap of the first and the last, which is `Room.reflect0` on `E^{n-1}`). -/
theorem condMeas_permInvariant {M R σ : ℝ} {g : E → ℝ} (hh : LLT.InH M R σ g) (k : ℕ) :
    Room.PermInvariant (LLT.condMeas g k) := by
  set G : Set (Equiv.Perm (Fin (k + 2))) :=
    {τ | (LLT.condMeas g k).map (fun x => x ∘ τ) = LLT.condMeas g k} with hG
  have hmul : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ ∈ G := by
    intro σ hσ τ hτ
    simp only [hG, Set.mem_ofPred_eq] at hσ hτ ⊢
    conv_rhs => rw [← hτ, ← hσ]
    rw [Measure.map_map (Room.measurable_perm τ) (Room.measurable_perm σ)]
    rfl
  have hcs : ∀ a b : Fin (k + 1), Equiv.swap a.castSucc b.castSucc ∈ G := fun a b =>
    condMeas_perm_of hh _ (mp_comp_swap a b) (emb_comp_swap a b)
  have h0l : Equiv.swap 0 (Fin.last (k + 1)) ∈ G :=
    condMeas_perm_of hh _ (Room.measurePreserving_reflect0 volume) emb_reflect0
  have hl : ∀ b : Fin (k + 1), Equiv.swap b.castSucc (Fin.last (k + 1)) ∈ G := by
    intro b
    by_cases hb : b = 0
    · subst hb; simpa using h0l
    · set f := Equiv.swap (0 : Fin (k + 2)) b.castSucc
      have hf : f ∈ G := by simpa using hcs 0 b
      have e := Equiv.swap_apply_apply f 0 (Fin.last (k + 1))
      have hb' : (0 : Fin (k + 2)) ≠ b.castSucc := by
        rw [← Fin.castSucc_zero]; exact fun h => hb (Fin.castSucc_injective _ h).symm
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
        (by rw [Ne, Fin.ext_iff]; simp) (Fin.castSucc_lt_last b).ne', Equiv.swap_inv] at e
      rw [e]; exact hmul _ (hmul _ hf _ h0l) _ hf
  have hone : (1 : Equiv.Perm (Fin (k + 2))) ∈ G := by
    simp only [hG, Set.mem_ofPred_eq, Equiv.Perm.coe_one, Function.comp_id]
    exact Measure.map_id
  have hsw : ∀ x y : Fin (k + 2), Equiv.swap x y ∈ G := by
    intro x y
    rcases Fin.eq_castSucc_or_eq_last x with ⟨a, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last y with ⟨b, rfl⟩ | rfl
      · exact hcs a b
      · exact hl a
    · rcases Fin.eq_castSucc_or_eq_last y with ⟨b, rfl⟩ | rfl
      · rw [Equiv.swap_comm]; exact hl b
      · rw [Equiv.swap_self]; exact hone
  intro τ
  exact Equiv.Perm.swap_induction_on τ hone fun f x y _ hf => hmul _ (hsw x y) _ hf

lemma embed_zero_eq_emb (k : ℕ) : Room.embed (m := k + 1) (0 : E) = LLT.emb k := by
  funext y; simp [Room.embed, LLT.emb]

/-- **The density lower bound** (`w_h ≥ (min_K h)^n / h^{*n}(0)` on `𝒯_n(K)`): if `g ≥ a ≥ 0`
on `K`, then `β_g ≥ (a^n / g^{*n}(0)) λ` with `λ = Room.lebTuples` the Lebesgue measure on
`𝒯_n(K)`, `n = k + 2`. -/
theorem condMeas_ge_leb {M R σ : ℝ} {g : E → ℝ} (hh : LLT.InH M R σ g) {K : Set E}
    (hKm : MeasurableSet K) (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (hlo : ∀ y ∈ K, a ≤ g y) :
    (ENNReal.ofReal (a ^ (k + 2)) / ENNReal.ofReal (LLT.convPow g (k + 2) 0)) •
      Room.lebTuples volume (k + 1) K 0 ≤ LLT.condMeas g k := by
  rw [Measure.le_iff]
  intro S hS
  rw [smul_apply, smul_eq_mul, Room.lebTuples_apply volume K 0 hS, LLT.condMeas,
    Measure.map_apply (LLT.measurable_emb k) hS, withDensity_apply _ (LLT.measurable_emb k hS),
    embed_zero_eq_emb, ← volume_pi]
  have hTm : MeasurableSet (LLT.emb k ⁻¹' Room.tuples (k + 1 + 1) K (0 : E)) :=
    LLT.measurable_emb k (Room.measurableSet_tuples hKm 0)
  set b := ENNReal.ofReal (a ^ (k + 2)) / ENNReal.ofReal (LLT.convPow g (k + 2) 0)
  calc b * volume (LLT.emb k ⁻¹' S ∩ LLT.emb k ⁻¹' Room.tuples (k + 1 + 1) K 0)
      = ∫⁻ _ in LLT.emb k ⁻¹' S ∩ LLT.emb k ⁻¹' Room.tuples (k + 1 + 1) K 0, b :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in LLT.emb k ⁻¹' S ∩ LLT.emb k ⁻¹' Room.tuples (k + 1 + 1) K 0,
          LLT.wt g k x / ENNReal.ofReal (LLT.convPow g (k + 2) 0) := by
        refine setLIntegral_mono' ((LLT.measurable_emb k hS).inter hTm) fun x hx => ?_
        refine ENNReal.div_le_div_right ?_ _
        rw [wt_eq_prod hh.nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ∏ _i : Fin (k + 2), a = a ^ (k + 2) := by simp
        rw [← h1]
        exact Finset.prod_le_prod₀ (fun i _ => ha) (fun i _ => hlo _ (hx.2.1 i))
    _ ≤ _ := lintegral_mono_set Set.inter_subset_left

end CondMeas

/-! ## One convex body: the parameters, the Fourier gap and the estimates of Lemma 103 -/

section Single

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {v₀ v₁ R ρ σ : ℝ} {K : Set E}

/-- The Fourier gap of `U(K)` for one convex body (the argument of `LLTB.fourierGapJohn` with a
ball of any radius): `sup_{|ξ| ≥ s} |û_K(ξ)| < 1` for every `s > 0`. -/
lemma gap_single (hKc : IsCompact K) (hKconv : Convex ℝ K) {b : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall b r ⊆ K) {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    ∀ s > 0, ∃ q < 1, ∀ ξ : E, s ≤ ‖ξ‖ → ‖charFun (unifSet K) ξ‖ ≤ q := by
  intro s hs
  set R0 := max D 1
  have hR0 : 0 < R0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set r₀ : ℝ := s / (2 * π)
  have hr₀ : 0 < r₀ := by positivity
  obtain ⟨qB, hqB, hgap⟩ := Thm113.ballInt_gap (E := E) hr hr₀
  set α := Thm113.alph E 0 r R0
  have hV1 := Thm113.vB_pos (E := E) hr
  have hVR := Thm113.vB_pos (E := E) hR0
  have hα : 0 < α := by unfold α Thm113.alph; positivity
  refine ⟨1 - α + α * qB, by nlinarith, fun ξ hξ => ?_⟩
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hvK : 0 < volume.real K := ENNReal.toReal_pos
    ((Metric.measure_closedBall_pos volume b hr).trans_le (measure_mono hball)).ne'
    hKc.measure_lt_top.ne
  set h : E → ℝ := K.indicator fun _ => (volume.real K)⁻¹
  have hH : Thm113.InH 0 r R0 K h := by
    refine ⟨hKc, hKconv, ⟨b, hball⟩, fun x hx y hy => (hD x hx y hy).trans (le_max_left _ _),
      ?_, fun y hy => ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
    · exact measurable_const.indicator hKm
    · simp [h, Set.indicator_of_notMem hy]
    · rw [integral_indicator hKm, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hvK.ne']
    · simp [h, Set.indicator_of_mem hy, mul_inv_cancel₀ hvK.ne']
    · simp [h, Set.indicator_of_mem hy, mul_inv_cancel₀ hvK.ne']
  set ξ' : E := -(2 * π)⁻¹ • ξ
  have hξ' : r₀ ≤ ‖ξ'‖ := by
    simp only [ξ', r₀, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs,
      abs_of_pos (show 0 < 2 * π by positivity)]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hξ (by positivity)
  rw [charFun_unifSet_eq_ft hKm ξ]
  refine (hH.norm_ft_le hr ξ').trans ?_
  have : ‖Thm113.ballInt E r ξ'‖ / Thm113.vB E r ≤ qB := by
    rw [div_le_iff₀ hV1]; exact hgap ξ' hξ'
  nlinarith

/-- A convex body with centroid `0` satisfies `LLTB.Body` with `v₀ = v₁ = |K|` and some
`R, ρ, σ > 0`, and has the Fourier gap. -/
lemma body_of (hKc : IsCompact K) (hKconv : Convex ℝ K) (hKi : (interior K).Nonempty)
    (hcen : Room.centroid K = 0) :
    ∃ R ρ σ : ℝ, 0 < R ∧ 0 < ρ ∧ 0 < σ ∧ 0 < volume.real K ∧
      Body (volume.real K) (volume.real K) R ρ σ K ∧
      ∀ s > 0, ∃ q < 1, ∀ ξ : E, s ≤ ‖ξ‖ → ‖charFun (unifSet K) ξ‖ ≤ q := by
  obtain ⟨x, hx⟩ := hKi
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hr2 : 0 < r / 2 := by linarith
  have hball : Metric.closedBall x (r / 2) ⊆ K := fun y hy =>
    interior_subset (hxr (Metric.closedBall_subset_ball (by linarith) hy))
  have hpos : 0 < volume K :=
    (Metric.measure_closedBall_pos volume x hr2).trans_le (measure_mono hball)
  have hvK : 0 < volume.real K := ENNReal.toReal_pos hpos.ne' hKc.measure_lt_top.ne
  have hcent : Large.cent K = 0 := by rw [Large.cent_eq_integral_unifSet]; exact hcen
  have hint : ∫ y in K, y = 0 := by
    have h := hcent
    rw [Large.cent] at h
    exact (smul_eq_zero.1 h).resolve_left (inv_ne_zero hvK.ne')
  set ρ := 2 * (r / 2) / (Module.finrank ℝ E + 1)
  have hρ : 0 < ρ := by positivity
  have hballc0 := Large.closedBall_cent_subset hKc hKconv hr2 hball
  have hballc : Metric.closedBall (0 : E) ρ ⊆ K := by rw [← hcent]; exact hballc0
  obtain ⟨R0, hR0⟩ := hKc.isBounded.exists_norm_le
  set R := max R0 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbdd : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy => (hR0 y hy).trans (le_max_left _ _)
  set σ := (ρ / 2) ^ 2 * volume.real (Metric.ball (0 : E) (ρ / 4)) / volume.real K
  have hσ : 0 < σ := by
    have : 0 < volume.real (Metric.ball (0 : E) (ρ / 4)) := ENNReal.toReal_pos
      (Metric.measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
    positivity
  refine ⟨R, ρ, σ, hR, hρ, hσ, hvK, ⟨hKc, hKconv, le_rfl, le_rfl, hbdd, hballc, hint,
    fun e he => ?_⟩, ?_⟩
  · have := Large.var_unifSet_ge hKc hρ hballc0 he
    rw [hcent] at this
    simpa only [sub_zero] using this
  · refine gap_single hKc hKconv hr2 hball (D := 2 * R) fun a ha b hb => ?_
    rw [dist_eq_norm]
    calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hbdd a ha, hbdd b hb]

/-- **The estimates of Lemma 103 for one body**, as used by `fix_of_body`: for every `ε > 0`
there is `N` such that for `j ≥ N` the convolution powers `h_ψ^{*(j+2)}`, `ψ ∈ 𝒞`, are bounded
below by some `c₀ > 0` on the ball of radius `R`, their logarithms are `ε`-Lipschitz there, and
`h_ψ^{*(j+3)}(0) > 0`. -/
lemma est_single (hB : Body v₀ v₁ R ρ σ K) (hv₀ : 0 < v₀) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hd : 1 ≤ Module.finrank ℝ E) (hR : 0 < R)
    (hgap : ∀ r > 0, ∃ q < 1, ∀ ξ : E, r ≤ ‖ξ‖ → ‖charFun (unifSet K) ξ‖ ≤ q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∃ c0 : ℝ, 0 < c0 ∧
      (∀ ψ ∈ Cset K, ∀ y : E, ‖y‖ ≤ R → c0 ≤ LLT.convPow (Hd K ψ) (j + 2) y) ∧
      (∀ ψ ∈ Cset K, ∀ y y' : E, ‖y‖ ≤ R → ‖y'‖ ≤ R →
        |log (LLT.convPow (Hd K ψ) (j + 2) y) - log (LLT.convPow (Hd K ψ) (j + 2) y')| ≤
          ε * ‖y - y'‖) ∧
      (∀ ψ ∈ Cset K, 0 < LLT.convPow (Hd K ψ) (j + 3) 0) := by
  set A := A1 E v₁ R ρ
  set M := exp A / v₀
  set σ1 := exp (-A) * σ
  have hσ1 : 0 < σ1 := by positivity
  set 𝓗 : Set (E → ℝ) := {h | ∃ ψ ∈ Cset K, h = Hd K ψ}
  have hH : ∀ h ∈ 𝓗, LLT.InH M R σ1 h := by
    rintro h ⟨ψ, hψ, rfl⟩; exact Hd_inH hB hv₀ hρ hψ
  have hgapH : ∀ r > 0, ∃ q < 1, ∀ h ∈ 𝓗, ∀ ξ : E, r ≤ ‖ξ‖ → ‖LLT.hatC h ξ‖ ≤ q := by
    intro r hr
    obtain ⟨q, hq, hq'⟩ := hgap (2 * π * r) (by positivity)
    have ha : 0 < exp (-A) := exp_pos _
    refine ⟨1 - exp (-A) + exp (-A) * q, by nlinarith, ?_⟩
    rintro h ⟨ψ, hψ, rfl⟩ ξ hξ
    refine (Hd_gap hB hv₀ hρ hψ ξ).trans ?_
    have : 2 * π * r ≤ ‖-(2 * π) • ξ‖ := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hξ (by positivity : (0 : ℝ) ≤ 2 * π)
    have := hq' _ this
    nlinarith
  set D := M * (1 + V0 E v₁ ρ) * v₁ + 2 * M * Module.finrank ℝ E * v₁ / ρ
  have hD : ∀ h ∈ 𝓗, ∀ y y' : E, ∫ z, |h (y - z) - h (y' - z)| ≤ D * ‖y - y'‖ := by
    rintro h ⟨ψ, hψ, rfl⟩ y y'
    exact Hd_l1 hB hv₀ hρ hd hψ y y'
  obtain ⟨N1, hN1⟩ := LLT.lip_log_convPow hR hσ1 hH hgapH hD R ε hε
  have hg0 : 0 < LLT.g0 E R := by unfold LLT.g0; positivity
  obtain ⟨N2, hN2⟩ := LLT.approx_center hR hσ1 hH hgapH R (LLT.g0 E R / 2) (by positivity)
  refine ⟨N1 + N2, fun j hj => ?_⟩
  have hm1 : N1 ≤ j + 2 := by omega
  have hm2 : N2 ≤ j + 2 := by omega
  set s := Real.sqrt ((j + 2 : ℕ) : ℝ) ^ Module.finrank ℝ E
  have hs : 0 < s := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  refine ⟨LLT.g0 E R / 2 / s, by positivity, fun ψ hψ y hy => ?_,
    fun ψ hψ y y' hy hy' => ?_, fun ψ hψ => ?_⟩
  · have hmem : Hd K ψ ∈ 𝓗 := ⟨ψ, hψ, rfl⟩
    have h1 := hN2 (j + 2) hm2 _ hmem y hy
    have h2 : LLT.g0 E R ≤ LLT.gaussD (Hd K ψ) 0 := LLT.gaussD_zero_ge (hH _ hmem) hR hσ1
    rw [div_le_iff₀ hs, mul_comm]
    have := (abs_le.1 h1).1
    linarith
  · exact (hN1 (j + 2) hm1 _ ⟨ψ, hψ, rfl⟩ y y' hy hy').2
  · exact (hN1 (j + 3) (by omega) _ ⟨ψ, hψ, rfl⟩ 0 0 (by simp [hR.le]) (by simp [hR.le])).1

/-- **Theorem 104 for one centred body, on `𝒞_η`**: for every `0 < η ≤ 1` there is `N` such
that for every `j ≥ N` (`n = j + 3`) there is a fixed point `ψ ∈ 𝒞_η` of `Ψ` whose conditioned
product `β_h = LLT.condMeas h_ψ (n - 2)` is an `n`-complete mix of `U(K)`. -/
theorem mix_eta (hS : SchauderFPT.{u}) (hB : Body v₀ v₁ R ρ σ K) (hv₀ : 0 < v₀) (hρ : 0 < ρ)
    (hσ : 0 < σ) (hd : 1 ≤ Module.finrank ℝ E) (hR : 0 < R)
    (hgap : ∀ r > 0, ∃ q < 1, ∀ ξ : E, r ≤ ‖ξ‖ → ‖charFun (unifSet K) ξ‖ ≤ q)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∃ ψ ∈ CsetR K η,
      IsCompleteMix (j + 3) (unifSet K) (LLT.condMeas (Hd K ψ) (j + 1)) ∧
      0 < LLT.convPow (Hd K ψ) (j + 3) 0 := by
  set ε := min η (η / R)
  have hε : 0 < ε := lt_min hη0 (div_pos hη0 hR)
  have hεη : ε ≤ η := min_le_left _ _
  have hεR : ε * R ≤ η := by
    calc ε * R ≤ η / R * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
      _ = η := by field_simp
  obtain ⟨N, hN⟩ := est_single hB hv₀ hρ hσ hd hR hgap ε hε
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨c0, hc0, hlow, hlip, hpos3⟩ := hN j hj
  have : CompactSpace K := isCompact_iff_compactSpace.mp hB.compact
  obtain ⟨ψ, hψR, hfix⟩ := fix_of_body hS hB hv₀ hρ hσ j hε.le hη1 hεη hεR hc0 hlow hlip
  have hψ := CsetR_subset hη1 hψR
  refine ⟨ψ, hψR, ?_, hpos3 ψ hψ⟩
  exact condMeas_isCompleteMix (Hd_inH hB hv₀ hρ hψ) hB.meas hB.bdd (hB.ne0 hv₀) hB.cen
    (fun p hp => Hd_of_not_mem hp) (j + 1) (hpos3 ψ hψ) (aFix K j ψ) (tv K ψ)
    (fix_marg hB hv₀ hρ j hc0 hlow hψ hfix (hpos3 ψ hψ))

/-- **`LLTB.cm_of_body` with the complete mix exposed**: under the same hypotheses, Schauder's
theorem gives a fixed point `ψ ∈ 𝒞` of `Ψ`, and for `h = h_ψ` (`LLTB.Hd`) the conditioned product
`β_h = LLT.condMeas h (j + 1)`, a measure on `(j + 3)`-tuples with sum `0`, is a
`(j + 3)`-complete mix of `U(K)`. -/
theorem cm_of_body_mix [CompactSpace K] (hS : SchauderFPT.{u}) (hB : Body v₀ v₁ R ρ σ K)
    (hv₀ : 0 < v₀) (hρ : 0 < ρ) (hσ : 0 < σ) (j : ℕ) {ε c0 : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hεR : ε * R ≤ 1) (hc0 : 0 < c0)
    (hlow : ∀ ψ ∈ Cset K, ∀ y : E, ‖y‖ ≤ R → c0 ≤ LLT.convPow (Hd K ψ) (j + 2) y)
    (hlip : ∀ ψ ∈ Cset K, ∀ y y' : E, ‖y‖ ≤ R → ‖y'‖ ≤ R →
      |log (LLT.convPow (Hd K ψ) (j + 2) y) - log (LLT.convPow (Hd K ψ) (j + 2) y')| ≤
        ε * ‖y - y'‖)
    (hpos3 : ∀ ψ ∈ Cset K, 0 < LLT.convPow (Hd K ψ) (j + 3) 0) :
    ∃ ψ ∈ Cset K, PsiMap K j ψ = ψ ∧
      IsCompleteMix (j + 3) (unifSet K) (LLT.condMeas (Hd K ψ) (j + 1)) := by
  obtain ⟨ψ, hψR, hfix⟩ := fix_of_body hS hB hv₀ hρ hσ j hε0 le_rfl hε hεR hc0 hlow hlip
  have hψ := CsetR_subset le_rfl hψR
  exact ⟨ψ, hψ, hfix, condMeas_isCompleteMix (Hd_inH hB hv₀ hρ hψ) hB.meas hB.bdd (hB.ne0 hv₀)
    hB.cen (fun p hp => Hd_of_not_mem hp) (j + 1) (hpos3 ψ hψ) (aFix K j ψ) (tv K ψ)
    (fix_marg hB hv₀ hρ j hc0 hlow hψ hfix (hpos3 ψ hψ))⟩

end Single

/-! ## The form and the decay (centred bodies) -/

section Decay

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {v₀ v₁ R ρ σ : ℝ} {K : Set E}

/-- From bounds for each `η = 1/(k+1)` to one sequence `η_n → 0`. -/
lemma seq_of_forall {P : ℕ → ℝ → Prop}
    (hP : ∀ k : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → P n (1 / ((k : ℝ) + 1))) :
    ∃ N : ℕ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ (∀ n, 0 < η n) ∧
      ∀ n, N ≤ n → P n (η n) := by
  choose Nf hNf using hP
  set M : ℕ → ℕ := fun k => ∑ i ∈ Finset.range (k + 1), Nf i
  have hMN : ∀ k, Nf k ≤ M k := fun k =>
    Finset.single_le_sum (f := Nf) (fun i _ => Nat.zero_le _) (Finset.self_mem_range_succ k)
  set kn : ℕ → ℕ := fun n => Nat.findGreatest (fun k => M k ≤ n) n
  refine ⟨M 0, fun n => 1 / ((kn n : ℝ) + 1), ?_, fun n => by positivity, fun n hn => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
    refine ⟨max k (M k), fun n hn => ?_⟩
    have hkn : k ≤ kn n :=
      Nat.le_findGreatest (le_of_max_le_left hn) (le_of_max_le_right hn)
    have hkn' : (k : ℝ) + 1 ≤ (kn n : ℝ) + 1 := by
      have : (k : ℝ) ≤ kn n := by exact_mod_cast hkn
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    calc 1 / ((kn n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hkn'
      _ < e := hk
  · have hs : M (kn n) ≤ n := Nat.findGreatest_spec (P := fun k => M k ≤ n) (Nat.zero_le n) hn
    exact hNf (kn n) n ((hMN _).trans hs)

open Classical in
/-- A function on `K` extended by `0`. -/
def extK (K : Set E) (ψ : K →ᵇ ℝ) (y : E) : ℝ := if hy : y ∈ K then ψ ⟨y, hy⟩ else 0

/-- The density `e^{ψ + a + ⟪v, ·⟫} u`, `u = 1_K / |K|`. -/
def formDens (K : Set E) (ψ : E → ℝ) (a : ℝ) (v : E) (y : E) : ℝ :=
  exp (ψ y + (a + ⟪v, y⟫)) * K.indicator (fun _ => (volume.real K)⁻¹) y

/-- **The form of `h_ψ`**: `h_ψ = e^{ψ + ℓ} u` with `ℓ(y) = log(|K| / Z_ψ) + ⟪v_ψ, y⟫` affine. -/
lemma Hd_eq_form (hB : Body v₀ v₁ R ρ σ K) (hv₀ : 0 < v₀) (hρ : 0 < ρ) {ψ : K →ᵇ ℝ}
    (hψ : ψ ∈ Cset K) :
    Hd K ψ = formDens K (extK K ψ) (log (volume.real K / Zt K ψ)) (tv K ψ) := by
  have hZ := Zt_pos hB hv₀ hρ hψ
  have hvK := hB.vpos hv₀
  funext y
  by_cases hy : y ∈ K
  · rw [Hd_eq, gE_of_mem hy, formDens, Set.indicator_of_mem hy]
    simp only [extK, hy, ↓reduceDIte]
    rw [exp_add, exp_add, exp_log (div_pos hvK hZ)]
    field_simp
  · rw [Hd_of_not_mem hy, formDens, Set.indicator_of_notMem hy, mul_zero]

/-- **Theorem 104, the form and the decay** (`lg:thm:large`), for a convex body `K` with centroid
`0` in dimension `d ≥ 1`, given Schauder's theorem: there are `N` and `η_n → 0` such that for
every `n = j + 3 ≥ N` there are `ψ` (bounded by `S` and `L`-Lipschitz on `K` with
`S + L ≤ η_n`), `a ∈ ℝ` and `v ∈ E` for which `h = e^{ψ + a + ⟪v, ·⟫} u` is a probability
density and the conditioned product `β_h = LLT.condMeas h (n - 2)` is an `n`-complete mix of
`U(K)`. -/
theorem thm104_decay (hS : SchauderFPT.{u}) (hd : 1 ≤ Module.finrank ℝ E) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKi : (interior K).Nonempty) (hcen : Room.centroid K = 0) :
    ∃ N : ℕ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ j : ℕ, N ≤ j + 3 →
      ∃ (ψ : E → ℝ) (a : ℝ) (v : E) (S L : ℝ),
        (∀ y ∈ K, |ψ y| ≤ S) ∧ (∀ y ∈ K, ∀ y' ∈ K, |ψ y - ψ y'| ≤ L * dist y y') ∧
        S + L ≤ η (j + 3) ∧ ∫ y, formDens K ψ a v y = 1 ∧
        IsCompleteMix (j + 3) (unifSet K) (LLT.condMeas (formDens K ψ a v) (j + 1)) := by
  obtain ⟨R, ρ, σ, hR, hρ, hσ, hvK, hB, hgap⟩ := body_of hKc hKconv hKi hcen
  set P : ℕ → ℝ → Prop := fun n e => ∀ j : ℕ, j + 3 = n →
    ∃ (ψ : E → ℝ) (a : ℝ) (v : E) (S L : ℝ),
      (∀ y ∈ K, |ψ y| ≤ S) ∧ (∀ y ∈ K, ∀ y' ∈ K, |ψ y - ψ y'| ≤ L * dist y y') ∧
      S + L ≤ 2 * e ∧ ∫ y, formDens K ψ a v y = 1 ∧
      IsCompleteMix (j + 3) (unifSet K) (LLT.condMeas (formDens K ψ a v) (j + 1)) with hPdef
  have hP : ∀ k : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → P n (1 / ((k : ℝ) + 1)) := by
    intro k
    have hη0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hη1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨N, hN⟩ := mix_eta hS hB hvK hρ hσ hd hR hgap hη0 hη1
    refine ⟨N + 3, fun n hn j hj => ?_⟩
    obtain ⟨ψ, hψR, hmix, -⟩ := hN j (by omega)
    have hψ := CsetR_subset hη1 hψR
    have hform := Hd_eq_form hB hvK hρ hψ
    refine ⟨extK K ψ, log (volume.real K / Zt K ψ), tv K ψ, 1 / ((k : ℝ) + 1),
      1 / ((k : ℝ) + 1), fun y hy => ?_, fun y hy y' hy' => ?_, by linarith, ?_, ?_⟩
    · simp only [extK, hy, ↓reduceDIte]; exact hψR.1 _
    · simp only [extK, hy, hy', ↓reduceDIte]; exact hψR.2 _ _
    · rw [← hform]; exact (Hd_inH hB hvK hρ hψ).int1
    · rw [← hform]; exact hmix
  obtain ⟨N, η, hη, -, hN⟩ := seq_of_forall hP
  refine ⟨N, fun n => 2 * η n, by simpa using hη.const_mul 2, fun j hj => hN (j + 3) hj j rfl⟩

end Decay

/-! ## Robustness -/

section Robustness

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {K : Set E}

/-- **Robustness for a centred body** (Theorem 104, last claim): for a convex body with
centroid `0` in dimension `d ≥ 1` there is `N` such that `U(K)` is robustly `(m+1)`-completely
mixable (Definition 90, `Robust.RobustlyCM m K`) for every `m ≥ N`. The measure is `β_h` of
`mix_eta`, and `b = (min_K h)^n / h^{*n}(0)` works for every `ρ` (`β_h ≥ b λ` on all of
`𝒯_n(K)`). -/
theorem robust_centred (hS : SchauderFPT.{u}) (hd : 1 ≤ Module.finrank ℝ E) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKi : (interior K).Nonempty) (hcen : Room.centroid K = 0) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Robust.RobustlyCM m K := by
  obtain ⟨R, ρ, σ, hR, hρ, hσ, hvK, hB, hgap⟩ := body_of hKc hKconv hKi hcen
  obtain ⟨N, hN⟩ := mix_eta hS hB hvK hρ hσ hd hR hgap one_pos le_rfl
  refine ⟨N + 2, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  obtain ⟨ψ, hψR, hmix, hn0⟩ := hN j (by omega)
  have hψ := CsetR_subset le_rfl hψR
  have hH := Hd_inH hB hvK hρ hψ
  have hperm : Room.PermInvariant (LLT.condMeas (Hd K ψ) (j + 1)) :=
    condMeas_permInvariant hH (j + 1)
  set a := exp (-A1 E (volume.real K) R ρ) / volume.real K
  have ha : 0 < a := by positivity
  have hlo : ∀ y ∈ K, a ≤ Hd K ψ y := fun y hy => ((tilt_facts hB hvK hρ hψ).2.2 y hy).1
  set b := ENNReal.ofReal (a ^ (j + 3)) / ENNReal.ofReal (LLT.convPow (Hd K ψ) (j + 3) 0)
  have hb0 : 0 < b := ENNReal.div_pos_iff.2
    ⟨(ENNReal.ofReal_pos.2 (pow_pos ha _)).ne', ENNReal.ofReal_ne_top⟩
  have hbt : b ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hn0).ne'
  intro r _
  refine ⟨b, hb0, hbt, LLT.condMeas (Hd K ψ) (j + 1), hmix.1, ?_, hperm, ?_, ?_⟩
  · rw [hcen, measure_eq_zero_iff_ae_notMem]
    filter_upwards [condMeas_sum (Hd K ψ) (j + 1),
      condMeas_supp hH hB.meas (fun p hp => Hd_of_not_mem hp) (j + 1)] with x h1 h2
    simp only [Set.mem_compl_iff, not_not]
    refine ⟨h2, ?_⟩
    rw [h1, smul_zero]
  · rw [Room.marginal_eq_of_permInvariant hperm 0]; exact hmix.2.2 0
  · rw [hcen]
    refine le_trans ?_ (condMeas_ge_leb hH hB.meas (j + 1) ha.le hlo)
    rw [Measure.le_iff]
    intro S hS
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self

/-- The shift `x ↦ (c + x_i)_i` of tuples. -/
def shT {n : ℕ} (c : E) (x : Fin n → E) : Fin n → E := (fun _ => c) + x

lemma measurable_shT {n : ℕ} (c : E) : Measurable (shT (n := n) c) := measurable_const_add _

lemma unifSet_translate (c : E) (K : Set E) :
    unifSet K = (unifSet ((fun x => c + x) ⁻¹' K)).map (fun x => c + x) := by
  have hr : (volume : Measure E).restrict K =
      ((volume : Measure E).restrict ((fun x => c + x) ⁻¹' K)).map (fun x => c + x) := by
    have h := MeasurableEquiv.restrict_map (MeasurableEquiv.addLeft c) (volume : Measure E) K
    have hm : (volume : Measure E).map (MeasurableEquiv.addLeft c) = volume :=
      map_add_left_eq_self volume c
    rw [hm] at h
    exact h
  show (volume K)⁻¹ • volume.restrict K = ((volume ((fun x => c + x) ⁻¹' K))⁻¹ •
    volume.restrict ((fun x => c + x) ⁻¹' K)).map (fun x => c + x)
  rw [Measure.map_smul, measure_preimage_add, ← hr]
  exact (measurable_const_add c).aemeasurable

lemma centroid_translate (c : E) (hKc : IsCompact K) (hpos : 0 < volume K) :
    Room.centroid K = c + Room.centroid ((fun x => c + x) ⁻¹' K) := by
  set K' := (fun x => c + x) ⁻¹' K
  have hK'c : IsCompact K' := (Homeomorph.addLeft c).isCompact_preimage.2 hKc
  have hpos' : 0 < volume K' := by rw [measure_preimage_add]; exact hpos
  have := Room.unifSet_isProb hK'c hpos'
  have hi : Integrable (fun x : E => x) (unifSet K') := Room.unifSet_integrable hK'c hpos'
  rw [Room.centroid, unifSet_translate c K, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const c) hi, integral_const]
  simp [Room.centroid, K']

lemma tuples_translate (n : ℕ) (K : Set E) (c c' : E) :
    shT c ⁻¹' Room.tuples n K (c + c') = Room.tuples n ((fun x => c + x) ⁻¹' K) c' := by
  ext x
  have hs : ∑ i, (c + x i) = ((n : ℕ) : ℝ) • c + ∑ i, x i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [Set.mem_preimage, Room.tuples, Set.mem_ofPred_eq, shT, Pi.add_apply]
  rw [hs, smul_add]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, add_left_cancel h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩

lemma innerBody_translate (c x : E) (r : ℝ) :
    c + x ∈ Room.innerBody K r ↔ x ∈ Room.innerBody ((fun y => c + y) ⁻¹' K) r := by
  simp only [Room.innerBody, Set.mem_ofPred_eq]
  constructor
  · intro h z hz
    exact h (by rw [Metric.mem_closedBall, dist_add_left]; exact hz)
  · intro h w hw
    have hw' : w - c ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub]
      rwa [Metric.mem_closedBall, dist_eq_norm] at hw
    have := h hw'
    simpa using this

lemma tuplesRho_translate (n : ℕ) (K : Set E) (c c' : E) (r : ℝ) :
    shT c ⁻¹' Robust.tuplesRho n K (c + c') r =
      Robust.tuplesRho n ((fun x => c + x) ⁻¹' K) c' r := by
  rw [Robust.tuplesRho, Robust.tuplesRho, Set.preimage_inter, tuples_translate]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, shT, Pi.add_apply, innerBody_translate]

lemma embed_translate {m : ℕ} (c c' : E) (y : Fin m → E) :
    Room.embed (c + c') (shT c y) = shT c (Room.embed c' y) := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Room.embed_last, shT, Pi.add_apply]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add]
    push_cast
    rw [add_smul, one_smul]
    abel
  · simp [Room.embed_castSucc, shT]

lemma lebTuples_translate {m : ℕ} (hKm : MeasurableSet K) (c c' : E) :
    (Room.lebTuples volume m ((fun x => c + x) ⁻¹' K) c').map (shT c) =
      Room.lebTuples volume m K (c + c') := by
  ext S hS
  have hmp : MeasurePreserving (shT (n := m) c) (Measure.pi fun _ => (volume : Measure E))
      (Measure.pi fun _ => volume) := measurePreserving_add_left _ _
  have hT : MeasurableSet (Room.tuples (m + 1) K (c + c')) := Room.measurableSet_tuples hKm _
  rw [Measure.map_apply (measurable_shT c) hS,
    Room.lebTuples_apply _ _ _ (measurable_shT c hS), Room.lebTuples_apply _ _ _ hS,
    ← hmp.measure_preimage (((Room.measurable_embed _ hS).inter
      (Room.measurable_embed _ hT)).nullMeasurableSet)]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, embed_translate]
  rw [← tuples_translate]
  rfl

/-- **Robustness is invariant under translation**: if `U(K - c)` is robustly
`(m+1)`-completely mixable, so is `U(K)` (the tuples, `λ` and `𝒯^ρ` move with the centroid). -/
theorem robustlyCM_translate {m : ℕ} (c : E) (hKc : IsCompact K) (hpos : 0 < volume K)
    (h : Robust.RobustlyCM m ((fun x => c + x) ⁻¹' K)) : Robust.RobustlyCM m K := by
  set K' := (fun x => c + x) ⁻¹' K
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hcK : Room.centroid K = c + Room.centroid K' := centroid_translate c hKc hpos
  intro r hr
  obtain ⟨b, hb, hbt, β, h1, h2, h3, h4, h5⟩ := h r hr
  have hsh := measurable_shT (n := m + 1) c
  have hperm : Room.PermInvariant (β.map (shT c)) := by
    intro τ
    rw [Measure.map_map (Room.measurable_perm τ) hsh]
    have : (fun x => x ∘ τ) ∘ shT (n := m + 1) c = shT c ∘ (fun x => x ∘ τ) := rfl
    rw [this, ← Measure.map_map hsh (Room.measurable_perm τ), h3 τ]
  refine ⟨b, hb, hbt, β.map (shT c), (by have := h1; infer_instance), ?_, hperm,
    ?_, ?_⟩
  · rw [Measure.map_apply hsh (Room.measurableSet_tuples hKm _).compl, Set.preimage_compl,
      hcK, tuples_translate]
    exact h2
  · rw [Room.marginal_eq_of_permInvariant hperm 0, Measure.map_map (measurable_pi_apply 0) hsh]
    have : (fun x : Fin (m + 1) → E => x 0) ∘ shT c = (fun y => c + y) ∘ (fun x => x 0) := rfl
    rw [this, ← Measure.map_map (measurable_const_add c) (measurable_pi_apply 0),
      ← Room.marginal_eq_of_permInvariant h3 0, h4, ← unifSet_translate]
  · rw [hcK, ← lebTuples_translate hKm]
    have hre : ((Room.lebTuples volume m K' (Room.centroid K')).map (shT c)).restrict
        (Robust.tuplesRho (m + 1) K (c + Room.centroid K') r) =
        ((Room.lebTuples volume m K' (Room.centroid K')).restrict
          (shT c ⁻¹' Robust.tuplesRho (m + 1) K (c + Room.centroid K') r)).map (shT c) :=
      MeasurableEquiv.restrict_map (MeasurableEquiv.addLeft (fun _ : Fin (m + 1) => c)) _ _
    rw [hre, tuplesRho_translate, ← Measure.map_smul]
    · exact Measure.map_mono h5 hsh
    · exact hsh.aemeasurable

/-- **Theorem 104, robustness** (`lg:thm:large`, last claim), for every convex body `K` in
dimension `d ≥ 1`, given Schauder's theorem: there is `N` such that `U(K)` is robustly
`n`-completely mixable (Definition 90, `Robust.RobustlyCM (n - 1) K`) for every `n ≥ N + 1`.
Bodies not centred at `0` are reduced to centred ones by `robustlyCM_translate`. -/
theorem thm104_robust (hS : SchauderFPT.{u}) (hd : 1 ≤ Module.finrank ℝ E) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) (hKi : (interior K).Nonempty) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Robust.RobustlyCM m K := by
  set c := Room.centroid K
  set K' := (fun x => c + x) ⁻¹' K
  have hK'c : IsCompact K' := (Homeomorph.addLeft c).isCompact_preimage.2 hKc
  have hK'conv : Convex ℝ K' := hKconv.translate_preimage_right c
  have hK'i : (interior K').Nonempty := by
    rw [show K' = (Homeomorph.addLeft c) ⁻¹' K from rfl,
      ← (Homeomorph.addLeft c).preimage_interior]
    obtain ⟨x, hx⟩ := hKi
    exact ⟨-c + x, by simpa using hx⟩
  have hpos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hKi).trans_le (measure_mono interior_subset)
  have hcen' : Room.centroid K' = 0 := by
    have h1 := centroid_translate c hKc hpos
    have h2 : c + Room.centroid K' = c + 0 := by rw [add_zero]; exact h1.symm
    exact add_left_cancel h2
  obtain ⟨N, hN⟩ := robust_centred hS hd hK'c hK'conv hK'i hcen'
  exact ⟨N, fun m hm => robustlyCM_translate c hKc hpos (hN m hm)⟩

end Robustness

end Mixes.LargeRobust
