import Mixes.PolyNumCor

/-!
# Corollary 96 (a) for the heptagon, with the actual corner cap

`cap7` is the supremum, over centres `c` in the unit disc `B`, of the area of
`corner 7 ∩ (c + B)` (the quantity of the second form of `N` in Theorem 95). A unit disc
`c + B` misses every point `x` with `|x| > 1` and `⟨x, c⟩ ≤ 0`. Let `T` be the triangle cut
from the corner at the vertex `-sec(π/7)` by the line `Re x = -1`; for the rotation `ω^j T`
(`ω = e^{2πi/7}`) with `j` maximising `Re(c ω^{-j})`, every point satisfies `⟨x, c⟩ ≤ 0`
(`miss_rot`). Hence `cap7 ≤ |P₇| - π - |T|` (`cap7_le`), with
`|T| = (sec(π/7) - 2 + cos(π/7))/sin(π/7) ≈ 0.02509` (`volume_Tri`), which together with the
exact value `∑_{3 ∤ j} 1/j² = 4π²/27` (`Ssum_three_seven`) gives condition (21) for `k = 7`,
`n = 3` (`cor96a_seven_cond`).

Main results: `cor96a_seven_cond`, `cor96a_seven_cm`, `cor96a_uncond` (every `k ≥ 7`), and
`hept_cm` (the heptagon for `n ∈ {3, 6, 7}` and every sum of these).
-/

open Real MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Mixes.PolyNum

open PolyB

lemma qle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.2 h

/-! ### `cos(π/7)`, `sin(π/7)` -/

lemma pi7_lo : (4487988 / 10 ^ 7 : ℝ) ≤ π / 7 := by linarith [pi_gt_d6]

lemma pi7_hi : π / 7 ≤ (448799 / 10 ^ 6 : ℝ) := by linarith [pi_lt_d6]

lemma cos7_ge : (9009688 / 10 ^ 7 : ℝ) ≤ cos (π / 7) := by
  have h1 := qle (show (9009688 / 10 ^ 7 : ℚ) ≤ cosQ (448799 / 10 ^ 6) 5 by decide +kernel)
  have h2 : (cosQ (448799 / 10 ^ 6) 5 : ℝ) ≤ cos ((448799 / 10 ^ 6 : ℚ) : ℝ) :=
    cosQ_le (by norm_num) 2
  push_cast at h1 h2
  have h3 : cos (448799 / 10 ^ 6 : ℝ) ≤ cos (π / 7) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_gt_three]) pi7_hi
  linarith

lemma cos7_le : cos (π / 7) ≤ (9009690 / 10 ^ 7 : ℝ) := by
  have h1 := qle (show cosQ (4487988 / 10 ^ 7) 4 ≤ (9009690 / 10 ^ 7 : ℚ) by decide +kernel)
  have h2 : cos ((4487988 / 10 ^ 7 : ℚ) : ℝ) ≤ (cosQ (4487988 / 10 ^ 7) 4 : ℝ) :=
    le_cosQ (by norm_num) 2
  push_cast at h1 h2
  have h3 : cos (π / 7) ≤ cos (4487988 / 10 ^ 7 : ℝ) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_gt_three]) pi7_lo
  linarith

lemma sin7_le : sin (π / 7) ≤ (4338838 / 10 ^ 7 : ℝ) := by
  have h1 := qle (show sinQ (448799 / 10 ^ 6) 8 ≤ (4338838 / 10 ^ 7 : ℚ) by decide +kernel)
  have h2 : sin ((448799 / 10 ^ 6 : ℚ) : ℝ) ≤ (sinQ (448799 / 10 ^ 6) 8 : ℝ) :=
    le_sinQ (by norm_num) (by norm_num) 4
  push_cast at h1 h2
  have h3 : sin (π / 7) ≤ sin (448799 / 10 ^ 6 : ℝ) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three]) pi7_hi
  linarith

lemma sin7_ge : (4338835 / 10 ^ 7 : ℝ) ≤ sin (π / 7) := by
  have h1 := qle (show (4338835 / 10 ^ 7 : ℚ) ≤ sinQ (4487988 / 10 ^ 7) 9 by decide +kernel)
  have h2 : (sinQ (4487988 / 10 ^ 7) 9 : ℝ) ≤ sin ((4487988 / 10 ^ 7 : ℚ) : ℝ) :=
    sinQ_le (by norm_num) (by norm_num) 4
  push_cast at h1 h2
  have h3 : sin (4487988 / 10 ^ 7 : ℝ) ≤ sin (π / 7) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three]) pi7_lo
  linarith

lemma secR7_eq : Poly.secR 7 = 1 / cos (π / 7) := by simp [Poly.secR]

lemma area7_eq : Poly.area 7 = 7 * (sin (π / 7) / cos (π / 7)) := by
  simp [Poly.area, tan_eq_sin_div_cos]

lemma tan7_le : sin (π / 7) / cos (π / 7) ≤ 0.48158 := by
  have := cos7_ge; have := sin7_le
  rw [div_le_iff₀ (by linarith)]; nlinarith

lemma secR7_le : Poly.secR 7 ≤ 11099165 / 10 ^ 7 := by
  have := cos7_ge
  rw [secR7_eq, div_le_iff₀ (by linarith)]; nlinarith

lemma one_lt_secR7 : 1 < Poly.secR 7 := by
  have := cos7_le
  rw [secR7_eq, lt_div_iff₀ (by linarith [cos7_ge])]; linarith

lemma lensR7_ge : (1.0416 : ℝ) ≤ Poly.lens (Poly.secR 7) := by
  have h := lens_ge_q (t := 982483 / 10 ^ 6) (L := 10416 / 10 ^ 4) (d := 11099165 / 10 ^ 7)
    (by norm_num) (by norm_num) (by norm_num)
    (by have := qle (show (11099165 / 10 ^ 7 : ℚ) ≤ 2 * cosQ (982483 / 10 ^ 6) 5 by
          decide +kernel)
        push_cast at this ⊢; linarith)
    (by decide +kernel)
  push_cast at h
  have h2 := lens_anti (by linarith [one_lt_secR7]) secR7_le (by norm_num)
  linarith

/-! ### The sum over `j` for `(k, n) = (7, 3)` -/

/-- `∑_{j ≥ 1, 3 ∤ 7j} 1/j² = (1 - 1/9) π²/6 = 4π²/27`. -/
theorem Ssum_three_seven : Poly.Ssum 3 7 = 4 * π ^ 2 / 27 := by
  have hz := hasSum_zeta_two
  set g : ℕ → ℝ := fun j => if 3 ∣ j * 7 then 1 / (j : ℝ) ^ 2 else 0 with hgdef
  have h3 : HasSum (fun m : ℕ => g (3 * m)) (π ^ 2 / 54) := by
    have := hz.mul_left (1 / 9)
    convert this using 1
    · funext m
      have hd : 3 ∣ 3 * m * 7 := ⟨m * 7, by ring⟩
      simp only [hgdef, hd, ite_true]
      push_cast
      rw [mul_pow, div_mul_div_comm, one_mul]; norm_num
    · ring
  have hg : HasSum g (π ^ 2 / 54) := by
    refine ((Function.Injective.hasSum_iff (g := fun m : ℕ => 3 * m)
      (fun a b h => by simpa using h) fun x hx => ?_).1 h3)
    simp only [hgdef, ite_eq_right_iff]
    intro hd
    exact absurd ⟨x / 3, show 3 * (x / 3) = x by omega⟩ hx
  have hf := hz.sub hg
  rw [Poly.Ssum, ← (show HasSum (fun j : ℕ => if ¬ 3 ∣ j * 7 then 1 / (j : ℝ) ^ 2 else 0)
      (4 * π ^ 2 / 27) from ?_).tsum_eq]
  convert hf using 1
  · funext j; by_cases h : 3 ∣ j * 7 <;> simp [hgdef, h]
  · ring


/-! ### The triangle at the vertex `-sec(π/7)` -/

/-- Half-width of the triangle at abscissa `u`. -/
def gT (u : ℝ) : ℝ := (1 + cos (π / 7) * u) / sin (π / 7)

/-- The triangle cut from the corner of `P₇` at the vertex `-sec(π/7)` by the line
`Re y = -1`. -/
def Tri : Set ℂ := {y | -Poly.secR 7 < y.re ∧ y.re < -1 ∧ |y.im| < gT y.re}

lemma continuous_gT : Continuous gT := by unfold gT; fun_prop

lemma measurableSet_Tri : MeasurableSet Tri :=
  (measurableSet_lt measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      (measurableSet_lt (continuous_abs.comp Complex.continuous_im).measurable
        (continuous_gT.comp Complex.continuous_re).measurable))

lemma Tri_eq : Tri = Complex.measurableEquivRealProd ⁻¹'
    regionBetween (fun u => -gT u) gT (Ioo (-Poly.secR 7) (-1)) := by
  ext y
  simp only [Tri, regionBetween, mem_preimage, Complex.measurableEquivRealProd_apply,
    mem_ofPred_eq, Set.mem_Ioo, abs_lt]
  tauto

/-- The area of the triangle: `|T| = (sec(π/7) - 2 + cos(π/7)) / sin(π/7)`. -/
theorem volume_Tri : volume Tri =
    ENNReal.ofReal ((Poly.secR 7 - 2 + cos (π / 7)) / sin (π / 7)) := by
  have hc := cos7_ge
  have hs := sin7_ge
  have hR1 := one_lt_secR7
  have hR := secR7_eq
  have hint : ∀ h : ℝ → ℝ, Continuous h → IntegrableOn h (Ioo (-Poly.secR 7) (-1)) :=
    fun h hh => hh.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [Tri_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_regionBetween (f := fun u => -gT u) continuous_gT.neg.measurable
      continuous_gT.measurable measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, volume_regionBetween_eq_integral (f := fun u => -gT u)
      (hint _ continuous_gT.neg)
      (hint _ continuous_gT) measurableSet_Ioo ?_]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ u ∈ uIcc (-Poly.secR 7) (-1), HasDerivAt
        (fun u => (2 * u + cos (π / 7) * u ^ 2) / sin (π / 7)) ((gT - fun u => -gT u) u) u := by
      intro u _
      have := (((hasDerivAt_id' u).const_mul 2).add
        ((hasDerivAt_pow 2 u).const_mul (cos (π / 7)))).div_const (sin (π / 7))
      convert this using 1
      simp only [Pi.sub_apply, gT]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_gT.sub continuous_gT.neg).intervalIntegrable _ _), hR]
    field_simp
    ring
  · intro u hu
    have hu1 : -Poly.secR 7 < u := hu.1
    rw [hR] at hu1
    have h0 : 0 ≤ 1 + cos (π / 7) * u := by
      have hcpos : 0 < cos (π / 7) := by linarith
      have := (div_lt_iff₀ hcpos).1 (show -1 / cos (π / 7) < u by rw [neg_div]; exact hu1)
      linarith
    have : 0 ≤ gT u := div_nonneg h0 (by linarith)
    linarith

/-- The vertex `-sec(π/7)` lies in `P₇`: `cos(2πm/7) ≥ -cos(π/7)` for every `m`. -/
lemma cos_ge_neg (m : ℤ) : -cos (π / 7) ≤ cos (2 * π * m / 7) := by
  have hR0 : 0 < Poly.secR 7 := by linarith [one_lt_secR7]
  have hc := cos7_ge
  have hv : ((Poly.secR 7 : ℝ) : ℂ) * Complex.exp ((π : ℂ) * Complex.I) ∈ poly 7 := by
    rw [mem_poly_polar (by norm_num), mem_ang_iff (by norm_num) hR0]
    refine ⟨3, ?_⟩
    have ha : arccos (1 / Poly.secR 7) = π / 7 := by
      rw [secR7_eq, one_div_one_div, arccos_cos (by positivity) (by linarith [pi_pos])]
    rw [ha]
    have e : π - (π / ((7 : ℕ) : ℝ) + 2 * π * ((3 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) = 0 := by
      push_cast; ring
    rw [e]; push_cast; simp
  rw [Complex.exp_pi_mul_I, mul_neg_one] at hv
  have h := (mem_poly_iff (by norm_num) _).1 hv m
  rw [re_mul_conj_ee] at h
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    zero_mul, add_zero, Nat.cast_ofNat] at h
  rw [secR7_eq] at h
  have hcpos : 0 < cos (π / 7) := by linarith
  have : -cos (2 * π * m / 7) ≤ cos (π / 7) := by
    have h' : -(1 / cos (π / 7)) * cos (2 * π * m / 7) ≤ 1 := h
    rw [neg_mul, one_div_mul_eq_div, neg_le, le_div_iff₀ hcpos] at h'
    linarith
  linarith

lemma Tri_sub_poly : Tri ⊆ poly 7 := by
  intro y hy
  obtain ⟨h1, h2, h3⟩ := hy
  have hc := cos7_ge; have hc' := cos7_le; have hs := sin7_ge
  set c := cos (π / 7) with hcdef
  set s := sin (π / 7) with hsdef
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have hR1 : -(1 / c) < y.re := by rw [← secR7_eq]; exact h1
  have hr : 1 - c * (-y.re) ≥ 0 := by
    have := (div_lt_iff₀ (show 0 < c by linarith)).1
      (show -1 / c < y.re by rw [neg_div]; exact hR1)
    linarith
  have hw : |y.im| * s ≤ 1 - c * (-y.re) := by
    have := (lt_div_iff₀ (show 0 < s by linarith)).1 h3
    linarith
  rw [mem_poly_iff (by norm_num)]
  intro m
  rw [re_mul_conj_ee]
  simp only [Nat.cast_ofNat]
  set α := 2 * π * (m : ℝ) / 7
  have hX := cos_ge_neg m
  set X := cos α
  set Y := |sin α|
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hXY : X ^ 2 + Y ^ 2 = 1 := by rw [sq_abs]; linarith [sin_sq_add_cos_sq α]
  have hCS : s * Y ≤ 1 + c * X := by
    nlinarith [sq_nonneg (c * Y + s * X), sq_nonneg (s * Y - c * X - 1)]
  have hsin : y.im * sin α ≤ |y.im| * Y := by
    rw [← abs_mul]; exact le_abs_self _
  have key : s ^ 2 * (y.re * X + |y.im| * Y) ≤ s ^ 2 := by
    have e1 : s * (|y.im| * s) * Y ≤ s * (1 - c * (-y.re)) * Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by linarith)) hY0
    have e2 : (1 - c * (-y.re)) * (s * Y) ≤ (1 - c * (-y.re)) * (1 + c * X) :=
      mul_le_mul_of_nonneg_left hCS hr
    have e3 : 0 ≤ (-y.re - c) * (X + c) := mul_nonneg (by linarith) (by linarith)
    have e4 : s ^ 2 * (y.re * X) = (1 - c ^ 2) * (y.re * X) := by rw [← hcs]; ring
    linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have := le_of_mul_le_mul_left (by linarith [key] : s ^ 2 * (y.re * X + |y.im| * Y) ≤ s ^ 2 * 1)
    hs2
  linarith

lemma Tri_sub_corner : Tri ⊆ corner 7 := by
  intro y hy
  refine ⟨Tri_sub_poly hy, fun hd => ?_⟩
  have h1 : ‖y‖ ≤ 1 := by simpa [disc] using hd
  have h2 := Complex.abs_re_le_norm y
  have h3 := hy.2.1
  rw [abs_of_neg (by linarith)] at h2
  linarith

/-! ### A rotated triangle is missed by every unit disc -/

lemma exists_rot (c : ℂ) : ∃ j : ℕ, j < 7 ∧
    0 ≤ (c * (starRingEnd ℂ) (ee 7 j)).re ∧
      7 / 10 * |(c * (starRingEnd ℂ) (ee 7 j)).im| ≤ (c * (starRingEnd ℂ) (ee 7 j)).re := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range 7)
    (fun j : ℕ => (c * (starRingEnd ℂ) (ee 7 j)).re) ⟨0, by simp⟩
  have hall : ∀ m : ℤ, (c * (starRingEnd ℂ) (ee 7 m)).re ≤ (c * (starRingEnd ℂ) (ee 7 j)).re := by
    intro m
    have h0 : 0 ≤ m % 7 := Int.emod_nonneg _ (by norm_num)
    have h1 : m % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
    have := hmax (m % 7).toNat (Finset.mem_range.2 (by omega))
    have e := ee_emod (k := 7) (by norm_num) m
    simp only [Nat.cast_ofNat] at e
    rwa [Int.toNat_of_nonneg h0, e] at this
  refine ⟨j, Finset.mem_range.1 hj, ?_⟩
  set c' := c * (starRingEnd ℂ) (ee 7 j) with hc'
  have hp := hall ((j : ℤ) + 1)
  have hm := hall ((j : ℤ) + (-1))
  rw [ee_add, map_mul, ← mul_assoc, ← hc', re_mul_conj_ee] at hp hm
  simp only [Nat.cast_ofNat, Int.cast_one, Int.cast_neg, mul_one, mul_neg] at hp hm
  have e1 : 2 * π * 1 / 7 = 2 * π / 7 := by ring
  rw [show -(2 * π) / 7 = -(2 * π / 7) by ring, cos_neg, sin_neg] at hm
  have hC : cos (2 * π / 7) ≤ √2 / 2 := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (by linarith [pi_pos])
  have hS : √2 / 2 ≤ sin (2 * π / 7) := by
    rw [← sin_pi_div_four]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith [pi_pos])
  have h2 : (1.4142 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2' : √2 ≤ (1.4143 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hC0 : 0 ≤ cos (2 * π / 7) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have ha : 0 ≤ c'.re := by nlinarith
  refine ⟨ha, ?_⟩
  have haC : 0 ≤ c'.re * cos (2 * π / 7) := mul_nonneg ha hC0
  rcases abs_cases c'.im with ⟨hb, hb0⟩ | ⟨hb, hb0⟩ <;> rw [hb]
  · nlinarith [mul_le_mul_of_nonneg_left hS hb0]
  · nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ -c'.im)]

lemma not_mem_ball_rot {c : ℂ} {j : ℕ} (h0 : 0 ≤ (c * (starRingEnd ℂ) (ee 7 j)).re)
    (h1 : 7 / 10 * |(c * (starRingEnd ℂ) (ee 7 j)).im| ≤ (c * (starRingEnd ℂ) (ee 7 j)).re)
    {y : ℂ} (hy : y ∈ Tri) : ee 7 j * y ∉ Metric.closedBall c 1 := by
  set c' := c * (starRingEnd ℂ) (ee 7 j) with hc'
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hc := cos7_ge; have hs := sin7_ge
  have hw : |y.im| < 23 / 100 := by
    refine lt_of_lt_of_le hy3 ?_
    rw [gT, div_le_iff₀ (by linarith)]
    nlinarith
  have hn : ‖ee 7 j * y - c‖ = ‖y - c'‖ := by
    have e : ee 7 j * y - c = ee 7 j * (y - c') := by
      rw [hc', mul_sub]
      congr 1
      rw [mul_comm c, ← mul_assoc, Complex.mul_conj', norm_ee]
      simp
    rw [e, norm_mul, norm_ee, one_mul]
  have hdot : y.re * c'.re + y.im * c'.im ≤ 0 := by
    have : y.im * c'.im ≤ |y.im| * |c'.im| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg y.im, abs_nonneg c'.im]
  intro hm
  rw [Metric.mem_closedBall, dist_eq_norm, hn] at hm
  have hsq : ‖y - c'‖ ^ 2 = (y.re - c'.re) ^ 2 + (y.im - c'.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have : ‖y - c'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y - c')]
  nlinarith

/-! ### The cap -/

/-- The supremum over `c ∈ B` of the area of `corner 7 ∩ (c + B)`. -/
def capE : ℝ≥0∞ := ⨆ c ∈ disc, volume (corner 7 ∩ Metric.closedBall c 1)

/-- The supremum over `c ∈ B` of the area of `corner 7 ∩ (c + B)`, as a real number. -/
def cap7 : ℝ := capE.toReal

lemma secR7_sub_nonneg : 0 ≤ Poly.secR 7 - 2 + cos (π / 7) := by
  have hc := cos7_ge
  have e : Poly.secR 7 - 2 + cos (π / 7) = (1 - cos (π / 7)) ^ 2 / cos (π / 7) := by
    rw [secR7_eq]; field_simp; ring
  rw [e]; exact div_nonneg (sq_nonneg _) (by linarith)

lemma volume_Tri_le : (Poly.secR 7 - 2 + cos (π / 7)) / sin (π / 7) ≤ Poly.area 7 - π := by
  have h := measure_mono (μ := volume) Tri_sub_corner
  rw [volume_Tri, p2_volume_corner (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith [p2_area_ge_pi (k := 7) (by norm_num)])).1 h

lemma vol_corner_ball_le (c : ℂ) : volume (corner 7 ∩ Metric.closedBall c 1) ≤
    ENNReal.ofReal (Poly.area 7 - π - (Poly.secR 7 - 2 + cos (π / 7)) / sin (π / 7)) := by
  obtain ⟨j, -, h0, h1⟩ := exists_rot c
  set T' := rot ((starRingEnd ℂ) (ee 7 j)) ⁻¹' Tri with hT'
  have hu : ‖(starRingEnd ℂ) (ee 7 j)‖ = 1 := by rw [Complex.norm_conj, norm_ee]
  have hmT' : MeasurableSet T' := (rot _).continuous.measurable measurableSet_Tri
  have hback : ∀ x, ee 7 j * ((starRingEnd ℂ) (ee 7 j) * x) = x := by
    intro x
    rw [← mul_assoc, Complex.mul_conj', norm_ee]; simp
  have hsub : T' ⊆ corner 7 := by
    intro x hx
    have hy : (starRingEnd ℂ) (ee 7 j) * x ∈ corner 7 := Tri_sub_corner hx
    rw [← hback x]
    refine ⟨?_, fun hd => hy.2 ?_⟩
    · rw [← nrm_eq_ee, mul_nrm_mem_poly (by norm_num)]; exact hy.1
    · rwa [← nrm_eq_ee, mul_mem_disc_iff norm_nrm] at hd
  have hvol : volume T' = volume Tri :=
    (measurePreserving_rot hu).measure_preimage measurableSet_Tri.nullMeasurableSet
  have hmiss : corner 7 ∩ Metric.closedBall c 1 ⊆ corner 7 \ T' := by
    rintro x ⟨hx, hb⟩
    refine ⟨hx, fun hxT => ?_⟩
    have := not_mem_ball_rot h0 h1 (y := (starRingEnd ℂ) (ee 7 j) * x) hxT
    rw [hback] at this
    exact this hb
  refine (measure_mono hmiss).trans ?_
  rw [measure_sdiff hsub hmT'.nullMeasurableSet (by rw [hvol, volume_Tri]; simp), hvol,
    volume_Tri, p2_volume_corner (by norm_num), ← ENNReal.ofReal_sub _
    (div_nonneg secR7_sub_nonneg (by linarith [sin7_ge]))]

lemma capE_le : capE ≤
    ENNReal.ofReal (Poly.area 7 - π - (Poly.secR 7 - 2 + cos (π / 7)) / sin (π / 7)) :=
  iSup₂_le fun c _ => vol_corner_ball_le c

lemma capE_ne_top : capE ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top capE_le

lemma cap7_nonneg : 0 ≤ cap7 := ENNReal.toReal_nonneg

/-- **The corner cap for `k = 7`**: `cap7 ≤ |P₇| - π - |T|`. -/
theorem cap7_le : cap7 ≤ Poly.area 7 - π - (Poly.secR 7 - 2 + cos (π / 7)) / sin (π / 7) :=
  ENNReal.toReal_le_of_le_ofReal (by linarith [volume_Tri_le]) capE_le

lemma vol_le_cap7 : ∀ c ∈ disc, volume (corner 7 ∩ Metric.closedBall c 1) ≤
    ENNReal.ofReal cap7 := by
  intro c hc
  rw [cap7, ENNReal.ofReal_toReal capE_ne_top]
  exact le_iSup₂ (f := fun c (_ : c ∈ disc) => volume (corner 7 ∩ Metric.closedBall c 1)) c hc

/-- Numerically, `cap7 ≤ 0.2044` (the paper's grid bound is `0.1279`; all seven corners
together have area about `0.2294`). -/
theorem cap7_le_num : cap7 ≤ 0.2044 := by
  have h := cap7_le
  have hc := cos7_ge; have hc' := cos7_le; have hs := sin7_ge; have hs' := sin7_le
  have hA : Poly.area 7 ≤ 7 * 0.48158 := by rw [area7_eq]; linarith [tan7_le]
  have hT : (0.02508 : ℝ) ≤ (Poly.secR 7 - 2 + cos (π / 7)) / sin (π / 7) := by
    rw [secR7_eq, le_div_iff₀ (by linarith)]
    have e : 1 / cos (π / 7) - 2 + cos (π / 7) = (1 - cos (π / 7)) ^ 2 / cos (π / 7) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith
  linarith [pi_gt_d6]


/-! ### Corollary 96 (a) -/

/-- **Corollary 96 (a), `k = 7`, condition (21)** with the second form of `N`,
`N = 2 cap7 / (|P₇| lens(sec π/7))`, for the actual corner cap `cap7` (the supremum over
`c ∈ B` of the area of `corner 7 ∩ (c + B)`) and the actual sum `Ssum 3 7 = 4π²/27`. -/
theorem cor96a_seven_cond :
    Poly.Cond21 3 7 (Poly.lens 1) (Poly.lens (Poly.secR 7)) 1 π (Poly.Ssum 3 7)
      (2 * cap7 / (Poly.area 7 * Poly.lens (Poly.secR 7))) := by
  have hpi := pi_pos
  have hpl := pi_gt_d6
  have hpu := pi_lt_d6
  have hl1 := Poly.lens_one_gt
  have hl := lensR7_ge
  have ht := tan7_le
  have hc := cos7_ge
  have hs := sin7_ge
  have hcap := cap7_le_num
  have hcap0 := cap7_nonneg
  set ℓ := Poly.lens (Poly.secR 7) with hℓ
  set t := sin (π / 7) / cos (π / 7) with htdef
  have htan : tan (π / ((7 : ℕ) : ℝ)) = t := by rw [tan_eq_sin_div_cos, htdef]; norm_num
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have h2k : ((3 : ℕ) - 1 : ℝ) * 1 / (7 : ℕ) = 2 / 7 := by norm_num
  refine ⟨by rw [h2k]; linarith, ?_⟩
  rw [h2k, Ssum_three_seven]
  have eW : Poly.W 3 7 1 ℓ (4 * π ^ 2 / 27) = 16 * t * π / (1323 * ℓ) := by
    simp only [Poly.W, htan]
    push_cast
    field_simp
    ring
  have hW : Poly.W 3 7 1 ℓ (4 * π ^ 2 / 27) ≤ 16 * 0.48158 * π / (1323 * 1.0416) := by
    rw [eW]; gcongr
  have hL : ((3 : ℕ) : ℝ) * Poly.W 3 7 1 ℓ (4 * π ^ 2 / 27) / (Poly.lens 1 - 2 / 7) ≤ 0.056 := by
    have h1 : 16 * 0.48158 * π / (1323 * 1.0416) ≤ 0.0055915 * π := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  have hA : Poly.area 7 ≤ 3.37106 := by rw [area7_eq]; linarith
  have hA0 : π ≤ Poly.area 7 := p2_area_ge_pi (by norm_num)
  have hq : 2 * cap7 / ℓ ≤ 0.3925 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hR : (0.0573 : ℝ) ≤ (1 / Poly.area 7 - 2 * cap7 / (Poly.area 7 * ℓ)) / π := by
    have e : (1 / Poly.area 7 - 2 * cap7 / (Poly.area 7 * ℓ)) / π =
        (1 - 2 * cap7 / ℓ) / (Poly.area 7 * π) := by
      field_simp
    rw [e, le_div_iff₀ (mul_pos (by linarith) hpi)]
    nlinarith [mul_le_mul hA hpu.le hpi.le (by linarith)]
  linarith

/-- **Corollary 96 (a), `k = 7`**: `U(P₇)` is `3`-completely mixable. -/
theorem cor96a_seven_cm : CompletelyMixable 3 (unifSet (poly 7)) := by
  have hl := lensR7_ge
  have hR2 : Poly.secR 7 ≤ 2 := p2_secR_le_two (by norm_num)
  have aF0R : aF 0 (Poly.secR 7 : ℂ) = Poly.lens (Poly.secR 7) :=
    aF_zero_eq_lens (by linarith [one_lt_secR7]) hR2
  have aF01 : aF 0 1 = Poly.lens 1 := by
    have := aF_zero_eq_lens (r := 1) zero_le_one one_le_two; simpa using this
  have hR : 0 < aF 0 (Poly.secR 7 : ℂ) := by rw [aF0R]; linarith
  refine thm95 PrekopaLeindler.plHyp 0 7 (by norm_num) hR
    (fun q hq => nu_le_cap PrekopaLeindler.plHyp (by norm_num) (by linarith) cap7_nonneg
      vol_le_cap7 hq) ?_
  rw [aF01, aF0R, hF00, aF00]
  exact cor96a_seven_cond

/-- **Corollary 96 (a), without hypotheses**: `U(P_k)` is `3`-completely mixable for every
`k ≥ 7`. -/
theorem cor96a_uncond : ∀ k : ℕ, 7 ≤ k → CompletelyMixable 3 (unifSet (poly k)) := by
  intro k hk
  rcases (show k = 7 ∨ 8 ≤ k by omega) with h | h
  · subst h; exact cor96a_seven_cm
  · exact cor96a_ge_eight_cm h

/-! ### The heptagon -/

/-- **The heptagon**: `U(P₇)` is `n`-completely mixable for `n = 3` (Corollary 96 (a)),
`n = 7` (its rotation of order `7`, Remark 81), and every sum of these (`ScaledB`, Remark 81):
every `n ≥ 3` except `4, 5, 8, 11`. -/
theorem hept_cm {n : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4) (h5 : n ≠ 5) (h8 : n ≠ 8) (h11 : n ≠ 11) :
    CompletelyMixable n (unifSet (poly 7)) := by
  have h3 := cor96a_seven_cm
  have h7 : CompletelyMixable 7 (unifSet (poly 7)) := cm_self (by norm_num)
  have h6 : CompletelyMixable 6 (unifSet (poly 7)) := ScaledB.completelyMixable_add_add h3 h3
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 3 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 14 ∨ (12 ≤ n ∧ n ≠ 14) by
      omega) with h | h | h | h | h | h | ⟨h, h'⟩
    · subst h; exact h3
    · subst h; exact h6
    · subst h; exact h7
    · subst h; exact ScaledB.completelyMixable_add_add h6 h3
    · subst h; exact ScaledB.completelyMixable_add_add h7 h3
    · subst h; exact ScaledB.completelyMixable_add_add h7 h7
    · have := ScaledB.completelyMixable_add_add
        (ih (n - 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) h3
      rwa [Nat.sub_add_cancel (by omega)] at this

end Mixes.PolyNum
