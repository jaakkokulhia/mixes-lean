import Mixes.Flat
import Mixes.ConeMix

/-!
# Corollary 84 (a), (c), (d), (e) for the bodies

Corollary 84 (`g:cor:flat`) of the mixes paper, as statements about the uniform distribution on
the body `K = {(z, y) : |z| ≤ 1, y ∈ r(z) F}` of Theorem 83 (`ScaledC.bodyK`, level first):

* `condP_of_antitone`: for every non-increasing `r ≥ 0` on `[0, 1]` and
  `h ≥ h* = e^{1/2}/(2e^{1/2} - 1)`, condition `(P_h)` holds (the bound of part (c));
* (a) `cor84a_homMix` (every complete mix of the levels, `n ≥ 3`, satisfies the fibre condition
  and gives a complete mix of `U(K)` by Theorem 62), `cor84a_body` (every `n ≥ 2`);
* `body_of_crude` (common form of (a) and (c): crude `(F_h)` at some `h ∈ [h*, 1)`);
* (c) `cor84c_body`; (d) `cor84d_body` (`ρ < 1/2`), `cor84d_body_all` (`0 ≤ ρ ≤ 1`);
  (e) `cor84e_body`;
* the planar bodies: `hexagon_eq`, `hexagon_cm` (the hexagons `conv{(±1, 0), (±ρ, ±1)}`,
  `1/4 ≤ ρ ≤ 1`), `octagon_eq`, `octagon_cm` (`{|y| ≤ 1, |z| ≤ 1, |y| + |z| ≤ 2 - e}`,
  `0 < e ≤ 2/3`).
-/

open Set MeasureTheory intervalIntegral
open scoped Pointwise

namespace Mixes

namespace FlatBody

open Module Homothetic ScaledC

/-! ## `(P_h)` for every non-increasing profile when `h ≥ h*` -/

/-- `h* = e^{1/2}/(2 e^{1/2} - 1) ≈ 0.7176`, the smallest `h` with `log (h / (2h - 1)) ≤ 1/2`. -/
noncomputable def hStar : ℝ := Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1)

lemma hStar_bounds : 1 / 2 < hStar ∧ hStar < 1 := by
  set E := Real.exp (1 / 2)
  have hE : 1 < E := by have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
  have hE2 : 0 < 2 * E - 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hStar, lt_div_iff₀ hE2]; linarith
  · rw [hStar, div_lt_one hE2]; linarith

/-- `(P_h)` for every non-increasing, continuous `r ≥ 0` on `[0, 1]` and `h* ≤ h < 1`:
`2 ∫_h^1 r^{k-1}/(2h - a) ≤ 2 r(h)^{k-1} log (h/(2h - 1)) ≤ r(h)^{k-1}` (the bound of the proof
of Corollary 84 (c), with `r(h)` in place of `r(0)`). -/
theorem condP_of_antitone {r : ℝ → ℝ} (hanti : AntitoneOn r (Icc 0 1))
    (hcont : ContinuousOn r (Icc 0 1)) (hr0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ r x) {h : ℝ}
    (hh : hStar ≤ h) (hh1 : h < 1) (k : ℕ) : Scaled.CondP r h k := by
  set E := Real.exp (1 / 2)
  have hE : 1 < E := by have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
  have hE2 : 0 < 2 * E - 1 := by linarith
  have hhE : E ≤ h * (2 * E - 1) := by rwa [hStar, div_le_iff₀ hE2] at hh
  have hh2 : 1 / 2 < h := by nlinarith
  have hh0 : 0 < h := by linarith
  have hden : ∀ a ∈ Icc h 1, 0 < 2 * h - a := fun a ha => by linarith [ha.2]
  have hsub : Icc h 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hh0.le le_rfl
  have hhI : h ∈ Icc (0:ℝ) 1 := ⟨hh0.le, hh1.le⟩
  have hci : ContinuousOn (fun a => r a ^ (k - 1) / (2 * h - a)) (Icc h 1) :=
    ((hcont.mono hsub).pow _).div (continuousOn_const.sub continuousOn_id)
      fun a ha => (hden a ha).ne'
  have hint : IntervalIntegrable (fun a => r a ^ (k - 1) / (2 * h - a)) volume h 1 := by
    rw [← uIcc_of_le hh1.le] at hci; exact hci.intervalIntegrable
  refine ⟨hint, ?_⟩
  have hci2 : ContinuousOn (fun a => r h ^ (k - 1) / (2 * h - a)) (Icc h 1) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun a ha => (hden a ha).ne'
  have hint2 : IntervalIntegrable (fun a => r h ^ (k - 1) / (2 * h - a)) volume h 1 := by
    rw [← uIcc_of_le hh1.le] at hci2; exact hci2.intervalIntegrable
  have hmono : ∫ a in h..1, r a ^ (k - 1) / (2 * h - a) ≤
      ∫ a in h..1, r h ^ (k - 1) / (2 * h - a) := by
    refine intervalIntegral.integral_mono_on hh1.le hint hint2 fun a ha => ?_
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (hr0 a (hsub ha)) ?_ _) (hden a ha).le
    exact hanti hhI (hsub ha) ha.1
  have hlog : ∫ a in h..1, r h ^ (k - 1) / (2 * h - a) =
      r h ^ (k - 1) * Real.log (h / (2 * h - 1)) := by
    have e : (fun a => r h ^ (k - 1) / (2 * h - a)) = fun a => r h ^ (k - 1) * (2 * h - a)⁻¹ := by
      funext a; rw [div_eq_mul_inv]
    rw [e, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) (2 * h),
      integral_inv_of_pos (by linarith) (by linarith)]
    congr 2; ring
  have hlog2 : Real.log (h / (2 * h - 1)) ≤ 1 / 2 := by
    rw [Real.log_le_iff_le_exp (div_pos hh0 (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith
  have hrh : 0 ≤ r h ^ (k - 1) := pow_nonneg (hr0 h hhI) _
  calc 2 * ∫ a in h..1, r a ^ (k - 1) / (2 * h - a)
      ≤ 2 * (r h ^ (k - 1) * Real.log (h / (2 * h - 1))) := by rw [← hlog]; linarith
    _ ≤ 2 * (r h ^ (k - 1) * (1 / 2)) := by gcongr
    _ = r h ^ (k - 1) := by ring

/-- **Corollary 84 (a)**, the conditions: if `r ≥ 0` is non-increasing and continuous on
`[0, 1]` with `r(1) ≥ r(0)/2`, then `(F_h)` (in its crude form `r(0) ≤ r(h) + r(1)`) and `(P_h)`
hold at `h = h*`, for every `k`. -/
theorem cor84a_cond {r : ℝ → ℝ} (hanti : AntitoneOn r (Icc 0 1))
    (hcont : ContinuousOn r (Icc 0 1)) (hr0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ r x)
    (h1 : r 0 / 2 ≤ r 1) (k : ℕ) :
    Scaled.CondF r hStar ∧ Scaled.CondP r hStar k := by
  obtain ⟨hs1, hs2⟩ := hStar_bounds
  refine ⟨Scaled.condF_of_crude hanti hs1.le hs2 ?_,
    condP_of_antitone hanti hcont hr0 le_rfl hs2 k⟩
  have : r 1 ≤ r hStar := hanti ⟨by linarith, hs2.le⟩ ⟨zero_le_one, le_rfl⟩ hs2.le
  linarith

/-! ## Corollary 84 (a): every complete mix of the levels satisfies the fibre condition -/

/-- **Corollary 84 (a)**, the fibre condition: if `r ≥ 0` is non-increasing on `[0, 1]` with
`r(1) ≥ r(0)/2` and `g` is its even extension `clampR r`, then for `n ≥ 3` levels in `[-1, 1]`,
`2 g(S_k) ≤ ∑_i g(S_i)` for every `k`. -/
theorem fibre_of_half {r : ℝ → ℝ} (hanti : AntitoneOn r (Icc 0 1))
    (hr0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ r x) (h1 : r 0 / 2 ≤ r 1)
    (heven : ∀ s, clampR r (-s) = clampR r s) {n : ℕ} (hn : 3 ≤ n) {S : Fin n → ℝ}
    (hS : ∀ i, S i ∈ Icc (-1:ℝ) 1) (k : Fin n) :
    2 * clampR r (S k) ≤ ∑ i, clampR r (S i) := by
  have hb : ∀ i, r 1 ≤ clampR r (S i) ∧ clampR r (S i) ≤ r 0 := by
    intro i
    have habs : clampR r (S i) = r |S i| := by
      have : clampR r (S i) = clampR r |S i| := by
        rcases abs_choice (S i) with e | e <;> rw [e]; exact (heven _).symm
      rw [this, clampR_eq ⟨by linarith [abs_nonneg (S i)], abs_le.2 (hS i)⟩]
    have hm : |S i| ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _, abs_le.2 (hS i)⟩
    rw [habs]
    exact ⟨hanti hm ⟨zero_le_one, le_rfl⟩ hm.2, hanti ⟨le_rfl, zero_le_one⟩ hm hm.1⟩
  have hr1 : 0 ≤ r 1 := hr0 1 ⟨zero_le_one, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hcard : (2 : ℝ) ≤ ((Finset.univ.erase k).card : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have : 2 ≤ n - 1 := by omega
    exact_mod_cast this
  have hsum : ((Finset.univ.erase k).card : ℝ) * r 1 ≤
      ∑ i ∈ Finset.univ.erase k, clampR r (S i) := by
    have := Finset.card_nsmul_le_sum (Finset.univ.erase k) (fun i => clampR r (S i)) (r 1)
      fun i _ => (hb i).1
    simpa [nsmul_eq_mul] using this
  have h2 : 2 * r 1 ≤ ((Finset.univ.erase k).card : ℝ) * r 1 :=
    mul_le_mul_of_nonneg_right hcard hr1
  linarith [(hb k).2]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

section Setting

variable {r : ℝ → ℝ} {F : Set V} (hF : IsCompact F) (hFi : (interior F).Nonempty)
  (hcen : ∫ y, y ∂(unifSet F) = 0) (hk : 1 ≤ finrank ℝ V)
  (hcont : ContinuousOn r (Icc (-1) 1)) (heven : ∀ z ∈ Icc (-1:ℝ) 1, r (-z) = r z)
  (hconc : ConcaveOn ℝ (Icc (-1) 1) r) (hr0 : ∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ r z)
  (hpos : ∀ z ∈ Ioo (-1:ℝ) 1, 0 < r z)

omit [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
  [(volume : Measure V).IsAddHaarMeasure] in
include hcont heven hconc hr0 in
lemma profile_facts :
    AntitoneOn r (Icc 0 1) ∧ ContinuousOn r (Icc 0 1) ∧ ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ r x := by
  have hsub : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  exact ⟨antitoneOn_of_even_concave hconc heven, hcont.mono hsub, fun x hx => hr0 x (hsub hx)⟩

include hF hFi hcen hk hcont heven hconc hr0 hpos

/-- **Corollary 84 (a)** (`g:cor:flat`), the paper's statement for complete mixes: in the setting
of Theorem 83, if `r(1) ≥ r(0)/2`, then for every `n ≥ 3` and **every** `n`-complete mix `P` of
the level law (density `∝ r^{k-1}` on `[-1, 1]`), the fibre condition holds `P`-a.s., and the
construction of Theorem 62 (`homMix`, with the joint mixes `Φ` of the scaled copies of `F`) is
an `n`-complete mix of `U(K)`. -/
theorem cor84a_homMix (h1 : r 0 / 2 ≤ r 1) {n : ℕ} (hn : 3 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {Φ : (Fin n → ℝ) → Ω → (Fin n → V)}
    (hΦ : Measurable (Function.uncurry Φ))
    (hmix : ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → (∃ i, lam i ≠ 0) →
      (∀ k, 2 * lam k ≤ ∑ i, lam i) →
      IsJointMix (fun i => (unifSet F).map (fun y => lam i • y)) (ρ.map (Φ lam)))
    {P : Measure (Fin n → ℝ)}
    (hP : IsCompleteMix n (levelDist (-1) 1 (clampR r) (finrank ℝ V)) P) :
    IsCompleteMix n (unifSet (bodyK r F))
      (homMix (clampR r) (fun s => (0:V) + s • (0:V)) 2 Φ P ρ) := by
  obtain ⟨hanti, -, hr0'⟩ := profile_facts hcont heven hconc hr0
  have hc := continuous_clampR hcont
  have hc0 : ∀ s ∈ Icc (-1:ℝ) 1, 0 ≤ clampR r s := fun s hs => by
    rw [clampR_eq hs]; exact hr0 s hs
  have hcp : ∀ s ∈ Ioo (-1:ℝ) 1, 0 < clampR r s := fun s hs => by
    rw [clampR_eq (Ioo_subset_Icc_self hs)]; exact hpos s hs
  have hmem : ∀ i, ∀ᵐ S ∂P, S i ∈ Icc (-1:ℝ) 1 := by
    intro i
    have h := levelDist_ae_mem (-1) 1 (clampR r) (finrank ℝ V)
    rw [← show P.map (fun x => x i) = levelDist (-1) 1 (clampR r) (finrank ℝ V) from
      hP.2.2 i] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  have hfib : ∀ᵐ S ∂P, ∀ k, 2 * clampR r (S k) ≤ ∑ i, clampR r (S i) := by
    filter_upwards [ae_all_iff.2 hmem] with S hS k
    exact fibre_of_half hanti hr0' h1 (clampR_neg heven) hn hS k
  rw [bodyK_eq]
  exact isCompleteMix_homMix (by norm_num) hc hc0 hcp 0 0 hF hFi hcen hk hΦ hmix
    (by omega) hP hfib

/-- **Corollary 84 (a)** (`g:cor:flat`), for the body: in the setting of Theorem 83 (`r` even,
concave, continuous, `≥ 0` on `[-1, 1]`, positive inside; `F` compact with nonempty interior,
centroid `0` and the scaling property with constant `2`), if `r(1) ≥ r(0)/2`, then `U(K)` is
`n`-completely mixable for every `n ≥ 2`. (Proof: Theorem 83 at `h = h*`.) -/
theorem cor84a_body (hsp : ScalingProperty (unifSet F) 2) (h1 : r 0 / 2 ≤ r 1) {n : ℕ}
    (hn : 2 ≤ n) : CompletelyMixable n (unifSet (bodyK r F)) := by
  obtain ⟨hanti, hcont', hr0'⟩ := profile_facts hcont heven hconc hr0
  obtain ⟨hFh, hP⟩ := cor84a_cond hanti hcont' hr0' h1 (finrank ℝ V + 1)
  obtain ⟨hs1, hs2⟩ := hStar_bounds
  exact thm83 hF hFi hcen hk hcont heven hconc hr0 hpos hsp hs1.le hs2 hP hFh hn

/-- **Corollary 84 (c)** (`g:cor:flat`), for the body: in the setting of Theorem 83, if
`r = r(0)` on `[0, h']` with `e^{1/2}/(2e^{1/2} - 1) ≤ h' < 1` (whatever `r` is on `[h', 1]`),
then `U(K)` is `n`-completely mixable for every `n ≥ 2`. -/
theorem cor84c_body (hsp : ScalingProperty (unifSet F) 2) {h' : ℝ}
    (hh : Real.exp (1 / 2) / (2 * Real.exp (1 / 2) - 1) ≤ h') (hh1 : h' < 1)
    (hflat : ∀ a ∈ Icc 0 h', r a = r 0) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (unifSet (bodyK r F)) := by
  obtain ⟨hanti, hcont', hr0'⟩ := profile_facts hcont heven hconc hr0
  have hs1 := hStar_bounds.1
  have hh' : hStar ≤ h' := hh
  obtain ⟨hFh, hP⟩ := Scaled.cor84c hanti hcont' hr0' hh hh1
    (hflat h' ⟨by linarith, le_rfl⟩) (finrank ℝ V + 1)
  exact thm83 hF hFi hcen hk hcont heven hconc hr0 hpos hsp (by linarith) hh1 hP hFh hn

/-- A common form of (a) and (c) (an observation, not a statement of the paper): in the setting
of Theorem 83, if the crude form of `(F_h)`, `r(0) ≤ r(h) + r(1)`, holds for some
`h* ≤ h < 1`, `h* = e^{1/2}/(2e^{1/2} - 1)`, then `U(K)` is `n`-completely mixable for every
`n ≥ 2`: `(P_h)` holds for every such `h` by `condP_of_antitone`. -/
theorem body_of_crude (hsp : ScalingProperty (unifSet F) 2) {h : ℝ} (hh : hStar ≤ h)
    (hh1 : h < 1) (hcrude : r 0 ≤ r h + r 1) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (unifSet (bodyK r F)) := by
  obtain ⟨hanti, hcont', hr0'⟩ := profile_facts hcont heven hconc hr0
  have hs1 := hStar_bounds.1
  exact thm83 hF hFi hcen hk hcont heven hconc hr0 hpos hsp (by linarith) hh1
    (condP_of_antitone hanti hcont' hr0' hh hh1 _)
    (Scaled.condF_of_crude hanti (by linarith) hh1 hcrude) hn

end Setting

/-! ## The double frusta (d) and the octagonal profiles (e) -/

/-- `z ↦ a - c |z|` is concave for `c ≥ 0`. -/
lemma concaveOn_sub_abs (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ univ (fun z : ℝ => a - c * |z|) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have h1 : |s * x + t * y| ≤ s * |x| + t * |y| := by
    calc |s * x + t * y| ≤ |s * x| + |t * y| := abs_add_le _ _
      _ = s * |x| + t * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  have e : s * (a - c * |x|) + t * (a - c * |y|) = (s + t) * a - c * (s * |x| + t * |y|) := by
    ring
  rw [e, hst]; linarith

/-- The profile of the double frustum, `r(z) = 1 - (1 - ρ)|z|`. -/
def rFr (ρ : ℝ) (z : ℝ) : ℝ := 1 - (1 - ρ) * |z|

/-- The profile of the octagonal bodies, `r(z) = min(1, 2 - e - |z|)`. -/
def rOct (e : ℝ) (z : ℝ) : ℝ := min 1 (2 - e - |z|)

lemma rFr_facts {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ContinuousOn (rFr ρ) (Icc (-1) 1) ∧ (∀ z ∈ Icc (-1:ℝ) 1, rFr ρ (-z) = rFr ρ z) ∧
    ConcaveOn ℝ (Icc (-1) 1) (rFr ρ) ∧ (∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ rFr ρ z) ∧
    (∀ z ∈ Ioo (-1:ℝ) 1, 0 < rFr ρ z) := by
  refine ⟨(by unfold rFr; fun_prop : Continuous (rFr ρ)).continuousOn, fun z _ => by simp [rFr],
    (concaveOn_sub_abs 1 (by linarith : (0:ℝ) ≤ 1 - ρ)).subset (subset_univ _) (convex_Icc _ _),
    fun z hz => ?_, fun z hz => ?_⟩
  · have := abs_le.2 hz
    simp only [rFr]; nlinarith [abs_nonneg z]
  · have := abs_lt.2 hz
    simp only [rFr]; nlinarith [abs_nonneg z]

lemma rOct_facts {e : ℝ} (he1 : e < 1) :
    ContinuousOn (rOct e) (Icc (-1) 1) ∧ (∀ z ∈ Icc (-1:ℝ) 1, rOct e (-z) = rOct e z) ∧
    ConcaveOn ℝ (Icc (-1) 1) (rOct e) ∧ (∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ rOct e z) ∧
    (∀ z ∈ Ioo (-1:ℝ) 1, 0 < rOct e z) := by
  refine ⟨(by unfold rOct; fun_prop : Continuous (rOct e)).continuousOn,
    fun z _ => by simp [rOct], ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have := (concaveOn_const (1:ℝ) convex_univ).inf (concaveOn_sub_abs (2 - e) zero_le_one)
    refine (this.subset (subset_univ _) (convex_Icc _ _)).congr fun z _ => ?_
    simp [rOct]
  · have := abs_le.2 hz
    simp only [rOct]; exact le_min zero_le_one (by linarith)
  · have := abs_lt.2 hz
    simp only [rOct]; exact lt_min one_pos (by linarith)

/-- **Corollary 84 (d)** (`g:cor:flat`), `0 ≤ ρ < 1/2`, for the body: the double frustum
`conv((F × {0}) ∪ (ρF × {±1}))`, `r(z) = 1 - (1 - ρ)|z|`, with `F` as in Theorem 83, `k ≥ 3`, or
`k = 2` and `ρ ≥ 1/4`: `U(K)` is `n`-completely mixable for every `n ≥ 2`
(Theorem 83 at `h = 1/(2(1 - ρ))`). -/
theorem cor84d_body {F : Set V} (hF : IsCompact F) (hFi : (interior F).Nonempty)
    (hcen : ∫ y, y ∂(unifSet F) = 0) (hk : 1 ≤ finrank ℝ V)
    (hsp : ScalingProperty (unifSet F) 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2)
    (hkρ : 2 ≤ finrank ℝ V ∨ 1 / 4 ≤ ρ) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (unifSet (bodyK (rFr ρ) F)) := by
  obtain ⟨hc, he, hcc, hr0, hp⟩ := rFr_facts hρ0 (by linarith)
  have hk' : 3 ≤ finrank ℝ V + 1 ∨ (finrank ℝ V + 1 = 2 ∧ 1 / 4 ≤ ρ) := by
    rcases hkρ with h | h
    · exact Or.inl (by omega)
    · rcases (show 2 ≤ finrank ℝ V ∨ finrank ℝ V = 1 by omega) with h2 | h2
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h⟩
  obtain ⟨hh, hh1, hFh, hP⟩ := Scaled.cor84d hρ0 hρ hk'
  exact thm83 hF hFi hcen hk hc he hcc hr0 hp hsp hh hh1 hP hFh hn

/-- **Corollary 84 (d)** (`g:cor:flat`), for the body, all `ρ`: the double frustum with
`r(z) = 1 - (1 - ρ)|z|`, `0 ≤ ρ ≤ 1`, and `k ≥ 3` or `ρ ≥ 1/4`, has `U(K)` `n`-completely mixable
for every `n ≥ 2` (`ρ ≥ 1/2` by part (a), `ρ < 1/2` by `cor84d_body`). -/
theorem cor84d_body_all {F : Set V} (hF : IsCompact F) (hFi : (interior F).Nonempty)
    (hcen : ∫ y, y ∂(unifSet F) = 0) (hk : 1 ≤ finrank ℝ V)
    (hsp : ScalingProperty (unifSet F) 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hkρ : 2 ≤ finrank ℝ V ∨ 1 / 4 ≤ ρ) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (unifSet (bodyK (rFr ρ) F)) := by
  rcases lt_or_ge ρ (1 / 2) with hρ | hρ
  · exact cor84d_body hF hFi hcen hk hsp hρ0 hρ hkρ hn
  · obtain ⟨hc, he, hcc, hr0, hp⟩ := rFr_facts hρ0 hρ1
    refine cor84a_body hF hFi hcen hk hc he hcc hr0 hp hsp ?_ hn
    simp only [rFr, abs_zero, abs_one]; linarith

/-- **Corollary 84 (e)** (`g:cor:flat`), for the body: `r(z) = min(1, 2 - e - |z|)`,
`0 < e < 1`, with `F` as in Theorem 83, `k ≥ 3`, or `k = 2` and `e ≤ 2/3`: `U(K)` is
`n`-completely mixable for every `n ≥ 2` (Theorem 83 at `h = (2 - e)/2`). -/
theorem cor84e_body {F : Set V} (hF : IsCompact F) (hFi : (interior F).Nonempty)
    (hcen : ∫ y, y ∂(unifSet F) = 0) (hk : 1 ≤ finrank ℝ V)
    (hsp : ScalingProperty (unifSet F) 2) {e : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hke : 2 ≤ finrank ℝ V ∨ e ≤ 2 / 3) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (unifSet (bodyK (rOct e) F)) := by
  obtain ⟨hc, hev, hcc, hr0, hp⟩ := rOct_facts he1
  have hk' : 3 ≤ finrank ℝ V + 1 ∨ (finrank ℝ V + 1 = 2 ∧ e ≤ 2 / 3) := by
    rcases hke with h | h
    · exact Or.inl (by omega)
    · rcases (show 2 ≤ finrank ℝ V ∨ finrank ℝ V = 1 by omega) with h2 | h2
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h⟩
  obtain ⟨hh, hh1, hFh, hP⟩ := Scaled.cor84e he0 he1 hk'
  exact thm83 hF hFi hcen hk hc hev hcc hr0 hp hsp hh hh1 hP hFh hn

/-! ## The planar bodies: hexagons and octagons -/

section Planar

/-- The hexagon `conv{(±1, 0), (±ρ, ±1)}` in coordinates `(y, z)` (the level `z` second, as in the
paper). -/
def hexagon (ρ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(1, 0), (-1, 0), (ρ, 1), (-ρ, 1), (ρ, -1), (-ρ, -1)}

/-- The octagon `{|y| ≤ 1, |z| ≤ 1, |y| + |z| ≤ 2 - e}` in coordinates `(y, z)`. -/
def octagon (e : ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |p.1| + |p.2| ≤ 2 - e}

/-- The exchange of the coordinates, `(z, y) ↦ (y, z)`. -/
noncomputable def swapL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

/-- The body `bodyK r [-1, 1]` (level first), with the coordinates exchanged, is
`{(y, z) : |z| ≤ 1, |y| ≤ r(z)}`. -/
lemma swap_image_bodyK {r : ℝ → ℝ} (hr : ∀ z ∈ Icc (-1:ℝ) 1, 0 ≤ r z) :
    (fun x => swapL x + 0) '' bodyK r (Icc (-1:ℝ) 1) =
      {p : ℝ × ℝ | |p.2| ≤ 1 ∧ |p.1| ≤ r p.2} := by
  ext ⟨y, z⟩
  simp only [mem_image, mem_ofPred_eq, add_zero]
  constructor
  · rintro ⟨⟨z', y'⟩, ⟨hz, hy⟩, he⟩
    have e : (y', z') = (y, z) := he
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hz, (Flat.mem_smul_Icc (hr _ (abs_le.1 hz))).1 hy⟩
  · rintro ⟨hz, hy⟩
    exact ⟨(z, y), ⟨hz, (Flat.mem_smul_Icc (hr _ (abs_le.1 hz))).2 hy⟩, rfl⟩

/-- The hexagon as an inequality set: for `0 ≤ ρ ≤ 1`,
`conv{(±1, 0), (±ρ, ±1)} = {(y, z) : |z| ≤ 1, |y| ≤ 1 - (1 - ρ)|z|}`. -/
theorem hexagon_eq_set {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    hexagon ρ = {p : ℝ × ℝ | |p.2| ≤ 1 ∧ |p.1| ≤ rFr ρ p.2} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [mem_ofPred_eq, rFr, abs_one, abs_zero, abs_neg, abs_of_nonneg hρ0] <;>
        constructor <;> linarith
    · intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, rFr] at hx hy ⊢
      have tri : ∀ u v : ℝ, |a * u + b * v| ≤ a * |u| + b * |v| := fun u v => by
        calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
          _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have t1 := tri x.1 y.1
      have t2 := tri x.2 y.2
      have h1 := mul_le_mul_of_nonneg_left hx.1 ha
      have h2 := mul_le_mul_of_nonneg_left hy.1 hb
      have h3 := mul_le_mul_of_nonneg_left hx.2 ha
      have h4 := mul_le_mul_of_nonneg_left hy.2 hb
      have h5 := mul_le_mul_of_nonneg_left t2 (by linarith : (0:ℝ) ≤ 1 - ρ)
      constructor
      · nlinarith
      · nlinarith
  · rintro ⟨y, z⟩ ⟨hz, hy⟩
    simp only at hz hy
    set S : Set (ℝ × ℝ) := {(1, 0), (-1, 0), (ρ, 1), (-ρ, 1), (ρ, -1), (-ρ, -1)}
    have hC : Convex ℝ (hexagon ρ) := convex_convexHull ℝ S
    have mem : ∀ q ∈ S, q ∈ hexagon ρ := fun q hq => subset_convexHull ℝ S hq
    set w := rFr ρ z with hw
    set s : ℝ := if 0 ≤ z then 1 else -1 with hs
    have hsz : |z| * s = z := by
      simp only [hs]; split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (not_le.1 h)]; ring
    have hz0 : 0 ≤ 1 - |z| := by linarith
    have hP : (w, z) ∈ hexagon ρ := by
      have h1 : ((1:ℝ), (0:ℝ)) ∈ hexagon ρ := mem _ (by simp [S])
      have h2 : (ρ, s) ∈ hexagon ρ := mem _ (by simp only [hs, S]; split_ifs <;> simp)
      have := hC h1 h2 hz0 (abs_nonneg z) (by ring)
      convert this using 1
      ext
      · simp only [hw, rFr, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith
    have hM : (-w, z) ∈ hexagon ρ := by
      have h1 : ((-1:ℝ), (0:ℝ)) ∈ hexagon ρ := mem _ (by simp [S])
      have h2 : (-ρ, s) ∈ hexagon ρ := mem _ (by simp only [hs, S]; split_ifs <;> simp)
      have := hC h1 h2 hz0 (abs_nonneg z) (by ring)
      convert this using 1
      ext
      · simp only [hw, rFr, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith
    rcases eq_or_lt_of_le ((abs_nonneg y).trans hy) with hw0 | hw0
    · have : y = 0 := abs_nonpos_iff.1 (hw0 ▸ hy)
      rw [this, hw0]; exact hP
    · have ha : 0 ≤ (w + y) / (2 * w) := div_nonneg (by linarith [neg_abs_le y]) (by linarith)
      have hb : 0 ≤ (w - y) / (2 * w) := div_nonneg (by linarith [le_abs_self y]) (by linarith)
      have := hC hP hM ha hb (by field_simp; ring)
      convert this using 1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring

/-- **Corollary 84 (d)**, the planar hexagons: for `0 ≤ ρ ≤ 1` the hexagon
`conv{(±1, 0), (±ρ, ±1)}` is the body `bodyK (1 - (1 - ρ)|·|) [-1, 1]` with the coordinates
exchanged. -/
theorem hexagon_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    hexagon ρ = (fun x => swapL x + 0) '' bodyK (rFr ρ) (Icc (-1:ℝ) 1) := by
  rw [hexagon_eq_set hρ0 hρ1, swap_image_bodyK (rFr_facts hρ0 hρ1).2.2.2.1]

/-- **Corollary 84 (e)**, the planar octagons: for `0 ≤ e < 1` the octagon
`{|y| ≤ 1, |z| ≤ 1, |y| + |z| ≤ 2 - e}` is the body `bodyK (min(1, 2 - e - |·|)) [-1, 1]` with the
coordinates exchanged. -/
theorem octagon_eq {e : ℝ} (he1 : e < 1) :
    octagon e = (fun x => swapL x + 0) '' bodyK (rOct e) (Icc (-1:ℝ) 1) := by
  rw [swap_image_bodyK (rOct_facts he1).2.2.2.1]
  ext ⟨y, z⟩
  simp only [octagon, mem_ofPred_eq, rOct, le_min_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
  · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, by linarith⟩

lemma segment_facts : IsCompact (Icc (-1:ℝ) 1) ∧ (interior (Icc (-1:ℝ) 1)).Nonempty ∧
    1 ≤ finrank ℝ ℝ := by
  refine ⟨isCompact_Icc, ?_, by simp⟩
  rw [interior_Icc]; exact ⟨0, by norm_num⟩

/-- **Corollary 84 (d)** (`g:cor:flat`), in the plane: for `1/4 ≤ ρ ≤ 1` the uniform distribution
on the hexagon `conv{(±1, 0), (±ρ, ±1)}` is `n`-completely mixable for every `n ≥ 2` (`ρ = 1` is the
square `[-1, 1]²`). -/
theorem hexagon_cm {ρ : ℝ} (hρ : 1 / 4 ≤ ρ) (hρ1 : ρ ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (unifSet (hexagon ρ)) := by
  obtain ⟨hc, hi, hk⟩ := segment_facts
  rw [hexagon_eq (by linarith) hρ1]
  exact ConeMix.completelyMixable_image_equiv (cor84d_body_all (V := ℝ) hc hi
    ScaledB.integral_unifSet_Icc hk Bridges.scalingProperty_segment (by linarith) hρ1
    (Or.inr hρ) hn) swapL 0

/-- **Corollary 84 (e)** (`g:cor:flat`), in the plane: for `0 < e ≤ 2/3` the uniform distribution
on the octagon `{|y| ≤ 1, |z| ≤ 1, |y| + |z| ≤ 2 - e}` is `n`-completely mixable for every
`n ≥ 2`. -/
theorem octagon_cm {e : ℝ} (he0 : 0 < e) (he : e ≤ 2 / 3) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (unifSet (octagon e)) := by
  obtain ⟨hc, hi, hk⟩ := segment_facts
  rw [octagon_eq (by linarith)]
  exact ConeMix.completelyMixable_image_equiv (cor84e_body (V := ℝ) hc hi
    ScaledB.integral_unifSet_Icc hk Bridges.scalingProperty_segment he0 (by linarith)
    (Or.inr he) hn) swapL 0

end Planar

end FlatBody

end Mixes
