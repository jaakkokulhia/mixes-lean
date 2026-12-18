import Mixes.PolyNumData

/-!
# Corollary 96 (b): certified lower bounds for `a₄ = λ₃` and `a₅ = λ₄`

`aF 1 x = λ₃(x) = ∫ 1_B(x - s) lens|s| ds` and `aF 2 x = λ₄(x) = ∫ lens|x - s| lens|s| ds`
(`cp_three_eq`). In polar coordinates `s = ρ e^{iθ}` around `0` both integrals are bounded below
by sums over the cells `ρ ∈ (i/50, (i+1)/50]`, `|θ| ∈ [j h, (j+1) h)`, `h = 157/2500`
(`lsum_le`): on a cell, `ρ ≥ i/50`, `lens ρ ≥ lens((i+1)/50) ≥ A_i/10⁶`, `cos θ ≥ C_{j+1}/10⁶`,
and `|x - s|² = x² + ρ² - 2xρ cos θ` is at most its value at an end of the radial interval.
The tables `tA`, `tC` are certified in `PolyNumData`; the cell sums are integers evaluated
by the kernel.

Main results: `aF1_secR9_ge : 2.9 ≤ a₄(sec π/9)`, `aF1_secR8_ge : 2.8 ≤ a₄(sec π/8)`,
`aF2_one_ge : 8.5 ≤ a₅(1)`, `aF2_secR9_ge : 8 ≤ a₅(sec π/9)` (with Prékopa–Leindler,
`PrekopaLeindler.plHyp`, for the monotonicity from `sec π/k` to a rational point above it).
-/

open Real MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Mixes.PolyNum

open PolyB

/-! ### `lens` -/

lemma norm_ofReal_nn {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

/-- `lens` is non-increasing on `[0, 2]` (from the monotonicity of `λ₂`). -/
lemma lens_anti {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 2) :
    Poly.lens s ≤ Poly.lens r := by
  have h := PrekopaLeindler.cp_anti 1 hr hrs
  have hs0 : 0 ≤ s := hr.trans hrs
  rw [cp_one_eq (by rw [norm_ofReal_nn hs0]; exact hs),
    cp_one_eq (by rw [norm_ofReal_nn hr]; linarith), norm_ofReal_nn hs0,
    norm_ofReal_nn hr] at h
  exact (ENNReal.ofReal_le_ofReal_iff (lens_nonneg hr (by linarith))).1 h

lemma lens_two_cos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) :
    Poly.lens (2 * cos t) = 2 * t - sin (2 * t) := by
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hsq : √(4 - (2 * cos t) ^ 2) = 2 * sin t := by
    rw [show 4 - (2 * cos t) ^ 2 = (2 * sin t) ^ 2 by
      linear_combination (-4 : ℝ) * sin_sq_add_cos_sq t, Real.sqrt_sq (by linarith)]
  have ha : arccos (2 * cos t / 2) = t := by
    rw [show 2 * cos t / 2 = cos t by ring, arccos_cos h0 (by linarith [pi_pos])]
  rw [Poly.lens, ha, hsq, sin_two_mul]; ring

lemma lens_ge_of_cos {d t : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 2 * cos t) (h0 : 0 ≤ t)
    (h1 : t ≤ π / 2) : 2 * t - sin (2 * t) ≤ Poly.lens d := by
  rw [← lens_two_cos h0 h1]
  exact lens_anti hd0 hd (by linarith [cos_le_one t])

/-- A rational lower bound for `lens d` from an angle `t` with `d ≤ 2 cos t`. -/
lemma lens_ge_q {t L : ℚ} {d : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 157 / 100) (hd0 : 0 ≤ d)
    (hd : d ≤ 2 * (cosQ t 5 : ℝ)) (hL : L ≤ 2 * t - sinQ (2 * t) 8) :
    (L : ℝ) ≤ Poly.lens d := by
  have ht1' : (t : ℝ) ≤ 157 / 100 := by
    have h := (Rat.cast_le (K := ℝ)).2 ht1; push_cast at h; linarith
  have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have hc : (cosQ t 5 : ℝ) ≤ cos t := cosQ_le (t := t) (by nlinarith) 2
  have hs : sin ((2 * t : ℚ) : ℝ) ≤ (sinQ (2 * t) 8 : ℝ) :=
    le_sinQ (t := 2 * t) (by linarith) (by nlinarith) 4
  push_cast at hs
  have hL' : (L : ℝ) ≤ 2 * t - (sinQ (2 * t) 8 : ℝ) := by exact_mod_cast hL
  have hpi := pi_gt_d2
  have := lens_ge_of_cos hd0 (hd.trans (by linarith)) ht0' (by linarith)
  linarith

/-! ### The tables -/

lemma tA_sound {k : ℕ} (hk : k < 100) :
    (0 : ℝ) ≤ (tA.getD k 0 : ℝ) ∧ (tA.getD k 0 : ℝ) / 10 ^ 6 ≤ Poly.lens ((k + 1) / 50) := by
  have h := tabOK_eq
  rw [tabOK, List.all_eq_true] at h
  have h := h k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨by exact_mod_cast h4, ?_⟩
  have h1' : ((k : ℝ) + 1) / 50 ≤ 2 * (cosQ (tT.getD k 0) 5 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 h1; push_cast at h; linarith
  have := lens_ge_q h2 h3 (by positivity) h1' h5
  push_cast at this; exact this

lemma tC_sound {j : ℕ} (hj : j ≤ 50) :
    (tC.getD j 0 : ℝ) / 10 ^ 6 ≤ cos (j * (157 / 2500)) := by
  have h := cosOK_eq
  rw [cosOK, List.all_eq_true] at h
  have h := h j (List.mem_range.2 (by omega))
  simp only [decide_eq_true_eq] at h
  have hj' : (j : ℚ) ≤ 50 := by exact_mod_cast hj
  have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have hc : (cosQ (j * (157 / 2500)) 9 : ℝ) ≤ cos ((j * (157 / 2500) : ℚ) : ℝ) :=
    cosQ_le (by nlinarith) 4
  have h' : ((((tC.getD j 0 : ℤ) : ℚ) / 10 ^ 6 : ℚ) : ℝ) ≤ (cosQ (j * (157 / 2500)) 9 : ℝ) := by
    exact_mod_cast h
  push_cast at h' hc
  linarith

/-! ### Sums -/

/-- A sum evaluated by the kernel. -/
def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumTo f n + f n

lemma sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, Finset.sum_range_succ]

/-! ### Polar cells -/

lemma volume_absIco {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume {θ : ℝ | a ≤ |θ| ∧ |θ| < b} = ENNReal.ofReal (2 * (b - a)) := by
  have e : {θ : ℝ | a ≤ |θ| ∧ |θ| < b} = Ioo (-b) b \ Ioo (-a) a := by
    ext θ
    simp only [mem_ofPred_eq, mem_sdiff, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩, fun h3 => ?_⟩
      have : |θ| < a := abs_lt.2 h3
      linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, abs_lt.2 ⟨h1, h2⟩⟩
      by_contra hc
      exact h3 (abs_lt.1 (not_le.1 hc))
  rw [e, measure_sdiff (Set.Ioo_subset_Ioo (by linarith) (by linarith))
    measurableSet_Ioo.nullMeasurableSet (by simp), Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1; ring

/-- The polar cell `ρ ∈ (i h_r, (i+1) h_r]`, `|θ| ∈ [j h_t, (j+1) h_t)`. -/
def pcell (hr ht : ℝ) (i j : ℕ) : Set (ℝ × ℝ) :=
  Ioc (i * hr) ((i + 1) * hr) ×ˢ {θ : ℝ | j * ht ≤ |θ| ∧ |θ| < (j + 1) * ht}

lemma measurableSet_pcell (hr ht : ℝ) (i j : ℕ) : MeasurableSet (pcell hr ht i j) :=
  measurableSet_Ioc.prod ((measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const))

lemma volume_pcell {hr ht : ℝ} (hr0 : 0 ≤ hr) (ht0 : 0 ≤ ht) (i j : ℕ) :
    volume (pcell hr ht i j) = ENNReal.ofReal (hr * (2 * ht)) := by
  have hj : (0 : ℝ) ≤ j * ht := by positivity
  rw [pcell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
    volume_absIco hj (by nlinarith), ← ENNReal.ofReal_mul (by nlinarith)]
  congr 1; ring

lemma pcell_unique {hr ht : ℝ} (hr0 : 0 < hr) (ht0 : 0 < ht) {i j i' j' : ℕ} {p : ℝ × ℝ}
    (h : p ∈ pcell hr ht i j) (h' : p ∈ pcell hr ht i' j') : i = i' ∧ j = j' := by
  simp only [pcell, mem_prod, Set.mem_Ioc, mem_ofPred_eq] at h h'
  have a1 : (i : ℝ) < i' + 1 := lt_of_mul_lt_mul_right (lt_of_lt_of_le h.1.1 h'.1.2) hr0.le
  have a2 : (i' : ℝ) < i + 1 := lt_of_mul_lt_mul_right (lt_of_lt_of_le h'.1.1 h.1.2) hr0.le
  have b1 : (j : ℝ) < j' + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h.2.1 h'.2.2) ht0.le
  have b2 : (j' : ℝ) < j + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt h'.2.1 h.2.2) ht0.le
  have a1' : i < i' + 1 := by exact_mod_cast a1
  have a2' : i' < i + 1 := by exact_mod_cast a2
  have b1' : j < j' + 1 := by exact_mod_cast b1
  have b2' : j' < j + 1 := by exact_mod_cast b2
  omega

/-- **Lower Riemann sums in polar coordinates.** If `v i j` bounds `ρ F(ρ e^{iθ})` from below on
the polar cell `(i, j)`, then `∑ v i j · h_r · 2 h_t ≤ ∫ F`. -/
theorem lsum_le (F : ℂ → ℝ≥0∞) {hr ht : ℝ} (hr0 : 0 < hr) (ht0 : 0 < ht) (nr nt : ℕ)
    (hπ : nt * ht ≤ π) (v : ℕ → ℕ → ℝ)
    (hv : ∀ i < nr, ∀ j < nt, ∀ ρ θ : ℝ, (ρ, θ) ∈ pcell hr ht i j →
      ENNReal.ofReal (v i j) ≤
        ENNReal.ofReal ρ * F ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :
    ∑ p ∈ Finset.range nr ×ˢ Finset.range nt,
        ENNReal.ofReal (v p.1 p.2) * ENNReal.ofReal (hr * (2 * ht)) ≤ ∫⁻ z, F z := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hsub : ∀ p ∈ Finset.range nr ×ˢ Finset.range nt,
      pcell hr ht p.1 p.2 ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := by
    intro p hp x hx
    have hj : p.2 < nt := Finset.mem_range.1 (Finset.mem_product.1 hp).2
    have hj' : ((p.2 : ℝ) + 1) ≤ nt := by exact_mod_cast hj
    simp only [pcell, mem_prod, Set.mem_Ioc, mem_ofPred_eq] at hx
    have h1 : (0 : ℝ) ≤ p.1 * hr := by positivity
    have h2 : ((p.2 : ℝ) + 1) * ht ≤ π := le_trans (by nlinarith) hπ
    have h3 := abs_lt.1 (lt_of_lt_of_le hx.2.2 h2)
    exact ⟨lt_of_le_of_lt h1 hx.1.1, h3.1, h3.2⟩
  calc ∑ p ∈ Finset.range nr ×ˢ Finset.range nt,
        ENNReal.ofReal (v p.1 p.2) * ENNReal.ofReal (hr * (2 * ht))
      = ∑ p ∈ Finset.range nr ×ˢ Finset.range nt, ∫⁻ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
          (pcell hr ht p.1 p.2).indicator (fun _ => ENNReal.ofReal (v p.1 p.2)) x := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [lintegral_indicator_const (measurableSet_pcell _ _ _ _),
          Measure.restrict_apply (measurableSet_pcell _ _ _ _), inter_eq_left.2 (hsub p hp),
          volume_pcell hr0.le ht0.le]
    _ = ∫⁻ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π, ∑ p ∈ Finset.range nr ×ˢ Finset.range nt,
          (pcell hr ht p.1 p.2).indicator (fun _ => ENNReal.ofReal (v p.1 p.2)) x :=
        (lintegral_finsetSum _ fun p _ =>
          measurable_const.indicator (measurableSet_pcell _ _ _ _)).symm
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : ∃ p ∈ Finset.range nr ×ˢ Finset.range nt, x ∈ pcell hr ht p.1 p.2
        · obtain ⟨p, hp, hxp⟩ := hx
          rw [Finset.sum_eq_single_of_mem p hp fun b _ hbp => indicator_of_notMem (fun hxb => hbp
            (by obtain ⟨h1, h2⟩ := pcell_unique hr0 ht0 hxb hxp; exact Prod.ext h1 h2)) _,
            indicator_of_mem hxp]
          have hp' := Finset.mem_product.1 hp
          have := hv p.1 (Finset.mem_range.1 hp'.1) p.2 (Finset.mem_range.1 hp'.2) x.1 x.2 hxp
          rw [p2_polar_symm, smul_eq_mul]
          exact this
        · rw [Finset.sum_eq_zero fun p hp => indicator_of_notMem (fun h => hx ⟨p, hp, h⟩) _]
          exact bot_le

/-! ### `λ₄` as a convolution of two lenses -/

lemma ind_disc_sub_comm (a b : ℂ) :
    disc.indicator (1 : ℂ → ℝ≥0∞) (a - b) = disc.indicator 1 (b - a) := by
  have e : a - b ∈ disc ↔ b - a ∈ disc := by
    simp only [disc, Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
  by_cases h : a - b ∈ disc
  · rw [indicator_of_mem h, indicator_of_mem (e.1 h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (e.2 h'))]

/-- `λ₄(x) = ∫ λ₂(x - s) λ₂(s) ds`. -/
theorem cp_three_eq (x : ℂ) : cp 3 x = ∫⁻ s, Poly96.Lf (x - s) * Poly96.Lf s := by
  have hm1 : Measurable (disc.indicator (1 : ℂ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_closedBall
  have hF : Measurable (Function.uncurry fun (y s : ℂ) =>
      disc.indicator 1 y * (disc.indicator 1 (x - y - s) * Poly96.Lf s)) := by
    refine (hm1.comp measurable_fst).mul ((hm1.comp ((measurable_const.sub measurable_fst).sub
      measurable_snd)).mul (Poly96.measurable_Lf.comp measurable_snd))
  rw [cp_succ, ← lintegral_indicator (s := disc) measurableSet_closedBall]
  have h1 : ∀ y, disc.indicator (fun y => cp 2 (x - y)) y =
      ∫⁻ s, disc.indicator 1 y * (disc.indicator 1 (x - y - s) * Poly96.Lf s) := by
    intro y
    have hmf : Measurable fun s => disc.indicator (1 : ℂ → ℝ≥0∞) (x - y - s) * Poly96.Lf s :=
      (hm1.comp (measurable_const.sub measurable_id)).mul Poly96.measurable_Lf
    rw [lintegral_const_mul _ hmf]
    by_cases h : y ∈ disc
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul, Poly96.cp_two_eq]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [lintegral_congr h1, lintegral_lintegral_swap hF.aemeasurable]
  congr 1; funext s
  have e : ∀ y, disc.indicator (1 : ℂ → ℝ≥0∞) y * (disc.indicator 1 (x - y - s) * Poly96.Lf s) =
      disc.indicator 1 y * disc.indicator 1 (y - (x - s)) * Poly96.Lf s := by
    intro y
    rw [show x - y - s = (x - s) - y by ring, ind_disc_sub_comm, mul_assoc]
  simp_rw [e]
  have hmg : Measurable fun y => disc.indicator (1 : ℂ → ℝ≥0∞) y * disc.indicator 1 (y - (x - s)) :=
    hm1.mul (hm1.comp (measurable_id.sub measurable_const))
  rw [lintegral_mul_const _ hmg,
    ← Poly96.cp_one_eq_int, Poly96.cp_one_eq_Lf]


/-! ### The cells -/

/-- `D² · 2500 · 10⁶ · (X² + ρ² - 2Xρc)` for `X = P/D`, `ρ = r/50`, `c = C/10⁶`. -/
def qv (P D : ℤ) (r : ℕ) (C : ℤ) : ℤ :=
  P * P * 2500 * 10 ^ 6 + r * r * D * D * 10 ^ 6 - 2 * P * r * D * 50 * C

/-- The larger of the two radial ends. -/
def qm (P D : ℤ) (i j : ℕ) : ℤ :=
  max (qv P D i (tC.getD (j + 1) 0)) (qv P D (i + 1) (tC.getD (j + 1) 0))

/-- The cell value for `λ₃` (in units of `1/(50 · 10⁶)`). -/
def cell3 (P D : ℤ) (i j : ℕ) : ℤ :=
  if qm P D i j ≤ D * D * 2500 * 10 ^ 6 then i * tA.getD i 0 else 0

/-- The first table entry `a = A_k` with `q ≤ (k+1)² S`, or `0`. -/
def lk (q S : ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: l, k => if q ≤ ((k : ℤ) + 1) ^ 2 * S then a else lk q S l (k + 1)

/-- The cell value for `λ₄` (in units of `1/(50 · 10¹²)`). -/
def cell4 (P D : ℤ) (i j : ℕ) : ℤ := i * tA.getD i 0 * lk (qm P D i j) (D * D * 10 ^ 6) tA 0

/-- The lower sum for `λ₃(P/D)`. -/
def tot3 (P D : ℤ) : ℤ := sumTo (fun i => sumTo (fun j => cell3 P D i j) 50) 100

/-- The lower sum for `λ₄(P/D)`. -/
def tot4 (P D : ℤ) : ℤ := sumTo (fun i => sumTo (fun j => cell4 P D i j) 50) 100

lemma lk_spec (q S : ℤ) (l : List ℤ) (k0 : ℕ) :
    lk q S l k0 = 0 ∨ ∃ k < l.length, lk q S l k0 = l.getD k 0 ∧
      q ≤ (((k0 + k : ℕ) : ℤ) + 1) ^ 2 * S := by
  induction l generalizing k0 with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    simp only [lk]
    split_ifs with h
    · exact Or.inr ⟨0, by simp, by simp, by simpa using h⟩
    · rcases ih (k0 + 1) with h0 | ⟨k, hk, he, hq⟩
      · exact Or.inl h0
      · refine Or.inr ⟨k + 1, by simp; omega, by simpa using he, ?_⟩
        convert hq using 4; push_cast; ring

lemma tA_length : tA.length = 100 := by decide

lemma quad_max {a b ρ β : ℝ} (ha : a ≤ ρ) (hb : ρ ≤ b) :
    ρ ^ 2 + β * ρ ≤ max (a ^ 2 + β * a) (b ^ 2 + β * b) := by
  by_cases h : ρ + a + β ≤ 0
  · exact le_max_of_le_left (by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 ha)])
  · exact le_max_of_le_right
      (by nlinarith [mul_nonneg (sub_nonneg.2 hb) (le_of_lt (by linarith : 0 < ρ + b + β))])

lemma cell_geom {P D : ℤ} (hP : 0 ≤ P) (hD : 0 < D) {i j : ℕ} (hj : j < 50) {ρ θ : ℝ}
    (h : (ρ, θ) ∈ pcell (1 / 50) (157 / 2500) i j) :
    (i : ℝ) / 50 < ρ ∧ ρ ≤ ((i : ℝ) + 1) / 50 ∧
      ‖(((P : ℝ) / D : ℝ) : ℂ) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤
        (qm P D i j : ℝ) / ((D : ℝ) ^ 2 * 2500 * 10 ^ 6) := by
  simp only [pcell, mem_prod, Set.mem_Ioc, mem_ofPred_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hX : (0 : ℝ) ≤ (P : ℝ) / D := div_nonneg (by exact_mod_cast hP) hD'.le
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hρ : 0 ≤ ρ := by linarith
  have hc := tC_sound (j := j + 1) (by omega)
  have hj' : ((j : ℝ) + 1) ≤ 50 := by exact_mod_cast hj
  have hcos : cos (((j : ℝ) + 1) * (157 / 2500)) ≤ cos θ := by
    rw [← Real.cos_abs θ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by nlinarith [pi_gt_d2]) h4.le
  push_cast at hc
  set c := (tC.getD (j + 1) 0 : ℝ) / 10 ^ 6 with hcdef
  set X := (P : ℝ) / D with hXdef
  have hK : (0 : ℝ) < (D : ℝ) ^ 2 * 2500 * 10 ^ 6 := by positivity
  have key : ∀ r : ℕ, (qv P D r (tC.getD (j + 1) 0) : ℝ) / ((D : ℝ) ^ 2 * 2500 * 10 ^ 6) =
      X ^ 2 + (((r : ℝ) / 50) ^ 2 + (-2 * X * c) * ((r : ℝ) / 50)) := by
    intro r
    rw [hXdef, hcdef]; unfold qv; push_cast; field_simp; ring
  refine ⟨by linarith, by linarith, ?_⟩
  rw [p2_normSq]
  have hq : (qm P D i j : ℝ) / ((D : ℝ) ^ 2 * 2500 * 10 ^ 6) =
      max (X ^ 2 + (((i : ℝ) / 50) ^ 2 + (-2 * X * c) * ((i : ℝ) / 50)))
        (X ^ 2 + ((((i : ℝ) + 1) / 50) ^ 2 + (-2 * X * c) * (((i : ℝ) + 1) / 50))) := by
    unfold qm
    rw [Int.cast_max, ← max_div_div_right hK.le, key i, key (i + 1)]
    push_cast; ring_nf
  rw [hq, max_add_add_left]
  have hm := quad_max (β := -2 * X * c) (a := (i : ℝ) / 50) (b := ((i : ℝ) + 1) / 50)
    (ρ := ρ) (by linarith) (by linarith)
  nlinarith [mul_nonneg hX hρ, mul_le_mul_of_nonneg_left (hc.trans hcos) (mul_nonneg hX hρ)]

lemma mem_disc_of_sq {z : ℂ} (h : ‖z‖ ^ 2 ≤ 1) : z ∈ disc := by
  simp only [disc, Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg z]

lemma Lf_polar {ρ θ : ℝ} (h0 : 0 ≤ ρ) (h2 : ρ ≤ 2) :
    Poly96.Lf ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = ENNReal.ofReal (Poly.lens ρ) := by
  have hn : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
    rw [p2_norm_polar, abs_of_nonneg h0]
  rw [Poly96.Lf, indicator_of_mem (by simp only [mem_ofPred_eq, hn]; exact h2), hn]

lemma cell3_sound {P D : ℤ} (hP : 0 ≤ P) (hD : 0 < D) {i j : ℕ} (hi : i < 100) (hj : j < 50)
    {ρ θ : ℝ} (h : (ρ, θ) ∈ pcell (1 / 50) (157 / 2500) i j) :
    ENNReal.ofReal ((cell3 P D i j : ℝ) / (50 * 10 ^ 6)) ≤ ENNReal.ofReal ρ *
      (disc.indicator 1 ((((P : ℝ) / D : ℝ) : ℂ) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Poly96.Lf ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  obtain ⟨h1, h2, h3⟩ := cell_geom hP hD hj h
  have hi' : (i : ℝ) + 1 ≤ 100 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ2 : ρ ≤ 2 := by linarith
  obtain ⟨hA0, hA⟩ := tA_sound hi
  unfold cell3
  split_ifs with hq
  · have hq' : (qm P D i j : ℝ) ≤ (D : ℝ) * D * 2500 * 10 ^ 6 := by exact_mod_cast hq
    have hK : (0 : ℝ) < (D : ℝ) ^ 2 * 2500 * 10 ^ 6 := by
      have : (0 : ℝ) < D := by exact_mod_cast hD
      positivity
    have hin := mem_disc_of_sq (h3.trans (by rw [div_le_one hK]; nlinarith))
    rw [indicator_of_mem hin, Pi.one_apply, one_mul, Lf_polar hρ0 hρ2]
    push_cast
    rw [show (i : ℝ) * (tA.getD i 0 : ℝ) / (50 * 10 ^ 6) =
        ((i : ℝ) / 50) * ((tA.getD i 0 : ℝ) / 10 ^ 6) by ring,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
      (ENNReal.ofReal_le_ofReal (hA.trans (lens_anti hρ0 h2 (by linarith))))
  · simp

lemma cell4_sound {P D : ℤ} (hP : 0 ≤ P) (hD : 0 < D) {i j : ℕ} (hi : i < 100) (hj : j < 50)
    {ρ θ : ℝ} (h : (ρ, θ) ∈ pcell (1 / 50) (157 / 2500) i j) :
    ENNReal.ofReal ((cell4 P D i j : ℝ) / (50 * 10 ^ 12)) ≤ ENNReal.ofReal ρ *
      (Poly96.Lf ((((P : ℝ) / D : ℝ) : ℂ) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Poly96.Lf ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  obtain ⟨h1, h2, h3⟩ := cell_geom hP hD hj h
  have hi' : (i : ℝ) + 1 ≤ 100 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ2 : ρ ≤ 2 := by linarith
  obtain ⟨hA0, hA⟩ := tA_sound hi
  unfold cell4
  rcases lk_spec (qm P D i j) (D * D * 10 ^ 6) tA 0 with h0 | ⟨k, hk, he, hq⟩
  · rw [h0]; simp
  rw [tA_length] at hk
  rw [he]
  obtain ⟨hB0, hB⟩ := tA_sound hk
  simp only [zero_add] at hq
  have hq' : (qm P D i j : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * ((D : ℝ) * D * 10 ^ 6) := by
    exact_mod_cast hq
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hK : (0 : ℝ) < (D : ℝ) ^ 2 * 2500 * 10 ^ 6 := by positivity
  set z := (((P : ℝ) / D : ℝ) : ℂ) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz2 : ‖z‖ ^ 2 ≤ (((k : ℝ) + 1) / 50) ^ 2 := by
    refine h3.trans ?_
    rw [div_le_iff₀ hK]
    nlinarith
  have hk' : (k : ℝ) + 1 ≤ 100 := by exact_mod_cast hk
  have hz : ‖z‖ ≤ ((k : ℝ) + 1) / 50 := by
    have := Real.sqrt_le_sqrt hz2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
  have hLz : Poly96.Lf z = ENNReal.ofReal (Poly.lens ‖z‖) := by
    rw [Poly96.Lf, indicator_of_mem (by simp only [mem_ofPred_eq]; linarith)]
  rw [hLz, Lf_polar hρ0 hρ2]
  push_cast
  rw [show (i : ℝ) * (tA.getD i 0 : ℝ) * (tA.getD k 0 : ℝ) / (50 * 10 ^ 12) =
      ((i : ℝ) / 50) * (((tA.getD k 0 : ℝ) / 10 ^ 6) * ((tA.getD i 0 : ℝ) / 10 ^ 6)) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (hB.trans (lens_anti (norm_nonneg _) hz (by linarith))))
      (ENNReal.ofReal_le_ofReal (hA.trans (lens_anti hρ0 h2 (by linarith)))))

lemma cell3_nonneg (P D : ℤ) {i : ℕ} (hi : i < 100) (j : ℕ) : 0 ≤ cell3 P D i j := by
  have h : (0 : ℤ) ≤ tA.getD i 0 := by exact_mod_cast (tA_sound hi).1
  unfold cell3; split_ifs <;> positivity

lemma cell4_nonneg (P D : ℤ) {i : ℕ} (hi : i < 100) (j : ℕ) : 0 ≤ cell4 P D i j := by
  have h : (0 : ℤ) ≤ tA.getD i 0 := by exact_mod_cast (tA_sound hi).1
  unfold cell4
  rcases lk_spec (qm P D i j) (D * D * 10 ^ 6) tA 0 with h0 | ⟨k, hk, he, -⟩
  · rw [h0]; simp
  · rw [tA_length] at hk
    have h' : (0 : ℤ) ≤ tA.getD k 0 := by exact_mod_cast (tA_sound hk).1
    rw [he]; positivity

/-- The double sum of the cells. -/
lemma sum_cells (f : ℕ → ℕ → ℤ) (c : ℝ) (n m : ℕ) :
    ∑ p ∈ Finset.range n ×ˢ Finset.range m, (f p.1 p.2 : ℝ) / c =
      (sumTo (fun i => sumTo (fun j => f i j) m) n : ℝ) / c := by
  rw [Finset.sum_product, sumTo_eq, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumTo_eq, Int.cast_sum, Finset.sum_div]

lemma ofReal_cells {n m : ℕ} {f : ℕ → ℕ → ℤ} (hf : ∀ i < n, ∀ j, 0 ≤ f i j) {c d : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) :
    ∑ p ∈ Finset.range n ×ˢ Finset.range m,
      ENNReal.ofReal ((f p.1 p.2 : ℝ) / c) * ENNReal.ofReal d =
      ENNReal.ofReal ((sumTo (fun i => sumTo (fun j => f i j) m) n : ℝ) / c * d) := by
  have hnn : ∀ p ∈ Finset.range n ×ˢ Finset.range m, 0 ≤ (f p.1 p.2 : ℝ) / c * d := by
    intro p hp
    have := hf p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1) p.2
    have : (0 : ℝ) ≤ f p.1 p.2 := by exact_mod_cast this
    positivity
  rw [← sum_cells, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := hf p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1) p.2
  have : (0 : ℝ) ≤ f p.1 p.2 := by exact_mod_cast this
  rw [ENNReal.ofReal_mul (by positivity)]

/-- `λ₃(X) ≥ tot3 / (50 · 10⁶) · (1/50) · (2 · 157/2500)` for `X = P/D ≥ 0`. -/
theorem aF_one_ge_tot {P D : ℤ} (hP : 0 ≤ P) (hD : 0 < D) {X : ℝ} (hX : X = (P : ℝ) / D) :
    (tot3 P D : ℝ) / (50 * 10 ^ 6) * (1 / 50 * (2 * (157 / 2500))) ≤ aF 1 (X : ℂ) := by
  subst hX
  have hπ : ((50 : ℕ) : ℝ) * (157 / 2500) ≤ π := by
    have := pi_gt_d2; norm_num; linarith
  have hs := lsum_le (fun s => disc.indicator 1 ((((P : ℝ) / D : ℝ) : ℂ) - s) * Poly96.Lf s)
    (hr := 1 / 50) (ht := 157 / 2500) (by norm_num) (by norm_num) 100 50 hπ
    (fun i j => (cell3 P D i j : ℝ) / (50 * 10 ^ 6))
    (fun i hi j hj ρ θ h => cell3_sound hP hD hi hj h)
  have e1 := ofReal_cells (n := 100) (m := 50) (f := cell3 P D)
    (fun i hi j => cell3_nonneg P D hi j)
    (c := 50 * 10 ^ 6) (d := 1 / 50 * (2 * (157 / 2500))) (by norm_num) (by norm_num)
  have e2 := Poly96.cp_two_eq ((((P : ℝ) / D : ℝ) : ℂ))
  have h3 : ENNReal.ofReal ((tot3 P D : ℝ) / (50 * 10 ^ 6) * (1 / 50 * (2 * (157 / 2500)))) ≤
      cp 2 ((((P : ℝ) / D : ℝ) : ℂ)) := by
    rw [tot3, ← e1, e2]; exact hs
  exact (ENNReal.ofReal_le_iff_le_toReal (cp_ne_top 2 _)).1 h3

/-- `λ₄(X) ≥ tot4 / (50 · 10¹²) · (1/50) · (2 · 157/2500)` for `X = P/D ≥ 0`. -/
theorem aF_two_ge_tot {P D : ℤ} (hP : 0 ≤ P) (hD : 0 < D) {X : ℝ} (hX : X = (P : ℝ) / D) :
    (tot4 P D : ℝ) / (50 * 10 ^ 12) * (1 / 50 * (2 * (157 / 2500))) ≤ aF 2 (X : ℂ) := by
  subst hX
  have hπ : ((50 : ℕ) : ℝ) * (157 / 2500) ≤ π := by
    have := pi_gt_d2; norm_num; linarith
  have hs := lsum_le (fun s => Poly96.Lf ((((P : ℝ) / D : ℝ) : ℂ) - s) * Poly96.Lf s)
    (hr := 1 / 50) (ht := 157 / 2500) (by norm_num) (by norm_num) 100 50 hπ
    (fun i j => (cell4 P D i j : ℝ) / (50 * 10 ^ 12))
    (fun i hi j hj ρ θ h => cell4_sound hP hD hi hj h)
  have e1 := ofReal_cells (n := 100) (m := 50) (f := cell4 P D)
    (fun i hi j => cell4_nonneg P D hi j)
    (c := 50 * 10 ^ 12) (d := 1 / 50 * (2 * (157 / 2500))) (by norm_num) (by norm_num)
  have e2 := cp_three_eq ((((P : ℝ) / D : ℝ) : ℂ))
  have h3 : ENNReal.ofReal ((tot4 P D : ℝ) / (50 * 10 ^ 12) * (1 / 50 * (2 * (157 / 2500)))) ≤
      cp 3 ((((P : ℝ) / D : ℝ) : ℂ)) := by
    rw [tot4, ← e1, e2]; exact hs
  exact (ENNReal.ofReal_le_iff_le_toReal (cp_ne_top 3 _)).1 h3

/-! ### The four bounds -/

lemma tot3_R9 : (29 : ℤ) * (50 * 10 ^ 6 * 50 * 2500) ≤ 10 * 314 * tot3 10643 10000 := by
  decide +kernel

lemma tot3_R8 : (28 : ℤ) * (50 * 10 ^ 6 * 50 * 2500) ≤ 10 * 314 * tot3 433 400 := by
  decide +kernel

lemma tot4_one : (85 : ℤ) * (50 * 10 ^ 12 * 50 * 2500) ≤ 10 * 314 * tot4 1 1 := by
  decide +kernel

lemma tot4_R9 : (8 : ℤ) * (50 * 10 ^ 12 * 50 * 2500) ≤ 314 * tot4 10643 10000 := by
  decide +kernel

lemma secR_le_of {k : ℕ} (hk : 3 ≤ k) {b X : ℚ} (hb : b ^ 2 ≤ 12)
    (hpb : π / k ≤ b) (hbπ : (b : ℝ) ≤ π) (hX : 0 < X) (hc : 1 / X ≤ cosQ b 5) :
    Poly.secR k ≤ X := by
  have hcq : (cosQ b 5 : ℝ) ≤ cos b := cosQ_le hb 2
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmono : cos (b : ℝ) ≤ cos (π / k) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) hbπ hpb
  have hc' : ((1 / X : ℚ) : ℝ) ≤ (cosQ b 5 : ℝ) := by exact_mod_cast hc
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  push_cast at hc'
  have hpos : 0 < cos (π / k) := lt_of_lt_of_le (by positivity) (hc'.trans (hcq.trans hmono))
  rw [Poly.secR, div_le_iff₀ hpos]
  have := hc'.trans (hcq.trans hmono)
  rw [div_le_iff₀ hX'] at this
  linarith

lemma secR9_le : Poly.secR 9 ≤ ((10643 / 10000 : ℚ) : ℝ) :=
  secR_le_of (by norm_num) (b := 34907 / 100000) (by norm_num)
    (by push_cast; linarith [pi_lt_d6]) (by push_cast; linarith [pi_gt_three]) (by norm_num)
    (by decide +kernel)

lemma secR8_le : Poly.secR 8 ≤ ((433 / 400 : ℚ) : ℝ) :=
  secR_le_of (by norm_num) (b := 3927 / 10000) (by norm_num)
    (by push_cast; linarith [pi_lt_d6]) (by push_cast; linarith [pi_gt_three]) (by norm_num)
    (by decide +kernel)

lemma aF_secR_ge {m k : ℕ} (hk : 3 ≤ k) {X : ℝ} (hX : Poly.secR k ≤ X) :
    aF m (X : ℂ) ≤ aF m (Poly.secR k : ℂ) :=
  p2_aF_anti PrekopaLeindler.plHyp
    (by rw [norm_ofReal_nn (le_trans zero_le_one (Poly.one_le_secR hk))]; exact hX)

/-- **`a₄(sec π/9) ≥ 2.9`** (true value about `3.1465`; the lower sum gives `2.9365`). -/
theorem aF1_secR9_ge : (2.9 : ℝ) ≤ aF 1 (Poly.secR 9 : ℂ) := by
  have h := aF_one_ge_tot (P := 10643) (D := 10000) (by norm_num) (by norm_num)
    (X := ((10643 / 10000 : ℚ) : ℝ)) (by push_cast; norm_num)
  have hk : (29 : ℝ) * (50 * 10 ^ 6 * 50 * 2500) ≤ 10 * 314 * (tot3 10643 10000 : ℝ) := by
    exact_mod_cast tot3_R9
  have hm := aF_secR_ge (m := 1) (by norm_num) secR9_le
  linarith

/-- **`a₄(sec π/8) ≥ 2.8`** (true value about `3.0747`; the lower sum gives `2.8634`). -/
theorem aF1_secR8_ge : (2.8 : ℝ) ≤ aF 1 (Poly.secR 8 : ℂ) := by
  have h := aF_one_ge_tot (P := 433) (D := 400) (by norm_num) (by norm_num)
    (X := ((433 / 400 : ℚ) : ℝ)) (by push_cast; norm_num)
  have hk : (28 : ℝ) * (50 * 10 ^ 6 * 50 * 2500) ≤ 10 * 314 * (tot3 433 400 : ℝ) := by
    exact_mod_cast tot3_R8
  have hm := aF_secR_ge (m := 1) (by norm_num) secR8_le
  linarith

/-- **`a₅(1) ≥ 8.5`** (true value about `9.2602`; the lower sum gives `8.5375`). -/
theorem aF2_one_ge : (8.5 : ℝ) ≤ aF 2 1 := by
  have h := aF_two_ge_tot (P := 1) (D := 1) (by norm_num) (by norm_num) (X := 1) (by norm_num)
  have hk : (85 : ℝ) * (50 * 10 ^ 12 * 50 * 2500) ≤ 10 * 314 * (tot4 1 1 : ℝ) := by
    exact_mod_cast tot4_one
  push_cast at h
  linarith

/-- **`a₅(sec π/9) ≥ 8`** (true value about `8.7417`; the lower sum gives `8.0419`). -/
theorem aF2_secR9_ge : (8 : ℝ) ≤ aF 2 (Poly.secR 9 : ℂ) := by
  have h := aF_two_ge_tot (P := 10643) (D := 10000) (by norm_num) (by norm_num)
    (X := ((10643 / 10000 : ℚ) : ℝ)) (by push_cast; norm_num)
  have hk : (8 : ℝ) * (50 * 10 ^ 12 * 50 * 2500) ≤ 314 * (tot4 10643 10000 : ℝ) := by
    exact_mod_cast tot4_R9
  have hm := aF_secR_ge (m := 2) (by norm_num) secR9_le
  linarith

end Mixes.PolyNum
