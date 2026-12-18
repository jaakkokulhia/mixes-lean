import Mixes.PolyNum

/-!
# Corollary 96 (b) and (d) without numerical hypotheses

The four floating-point bounds of `Poly96.cor96d_noc` are replaced by the certified bounds of
`PolyNum` (`a₄(sec π/9) ≥ 2.9`, `a₄(sec π/8) ≥ 2.8`, `a₅(1) ≥ 8.5`, `a₅(sec π/9) ≥ 8`),
which are weaker than the paper's figures (`3.143`, `3.071`, `9.242`, `8.724`) but suffice for
condition (21); together with `a₄(1) = 3π²/4 - 4` (`Poly96.aF_one_one`), `c₄ = π³ - 16π/3`
(`Poly96.aF_two_zero`) and Prékopa–Leindler (`PrekopaLeindler.plHyp`).

Main results: `cor96b_four_uncond`, `cor96b_four_eight_uncond`, `cor96b_five_uncond` (condition
(21) for the actual `a₄`, `a₅`, `c₄`, and the complete mixability), `cor96d_noc_uncond`,
`cor96d_noc_iff_uncond`.
-/

open Real MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Mixes.PolyNum

open PolyB

/-- (21) for `n = 4`, `k ≥ 9`, from `a₄(1) ≥ 3.398` and `a₄(sec π/9) ≥ 2.9`. -/
lemma cond21_four {a : ℝ → ℝ} (ha : AntitoneOn a (Icc 1 2)) (ha1 : 3.398 ≤ a 1)
    (ha9 : 2.9 ≤ a (Poly.secR 9)) {k : ℕ} (hk : 9 ≤ k) :
    Poly.Cond21 4 k (a 1) (a (Poly.secR k)) π (π ^ 2 - 3 / 4 * √3 * π) (Poly.Ssum 4 k)
      (Poly.Nb 4 k π (a (Poly.secR k))) := by
  obtain ⟨hR1, hR2, hR9, ht1, ht2⟩ := Poly.trig_ge_nine hk
  have hpi := pi_pos
  have haR : a (Poly.secR 9) ≤ a (Poly.secR k) :=
    ha ⟨hR1, by linarith⟩ ⟨by linarith, by linarith⟩ hR2
  have hpl := pi_gt_d6
  have hpu := pi_lt_d6
  apply Poly.cond21_of_bounds (a10 := 3.398) (aR0 := 2.9) (c2u := π) (c1u := 5.7886)
    (τ := 1.0435) (k0 := 9) (by norm_num) (by norm_num) (by exact_mod_cast hk)
    (by linarith) (by norm_num) ha1 le_rfl hpi.le Poly.c3_le Poly.c3_pos (Poly.Ssum_nonneg _ _)
    (Poly.Ssum_le _ _) ht1 ht2
  · push_cast; linarith
  · push_cast
    rw [div_le_one (by norm_num)]; nlinarith
  · push_cast
    have hL : 4 * (2 * (4 - 1) * π * 1.0435 * π ^ 2 / (6 * 9 ^ 3 * 2.9)) /
        (3.398 - (4 - 1) * π / 9) ≤ (0.0261 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have : π ^ 3 ≤ 31.0063 := by
        have := pow_le_pow_left₀ hpi.le hpu.le 3; norm_num at this; linarith
      have e : 4 * (2 * (4 - 1) * π * 1.0435 * π ^ 2 / (6 * 9 ^ 3 * 2.9)) =
          (24 * 1.0435 / (6 * 729 * 2.9)) * π ^ 3 := by ring
      rw [e]; linarith
    have hR : (0.0288 : ℝ) ≤ (1 - (4 - 1) * π * (1.0435 - 1) * π / 2.9) /
        (1.0435 * π * 5.7886) := by
      rw [le_div_iff₀ (by positivity)]
      have hp2 : π ^ 2 ≤ 9.8697 := by nlinarith
      have e : (4 - 1) * π * (1.0435 - 1) * π / 2.9 = (3 * 0.0435 / 2.9) * π ^ 2 := by ring
      rw [e]; linarith
    linarith

/-- (21) for `n = 5`, `k ≥ 9`, from `a₅(1) ≥ 8.5`, `a₅(sec π/9) ≥ 8` and `0 < c₄ ≤ 14.252`. -/
lemma cond21_five {a : ℝ → ℝ} (ha : AntitoneOn a (Icc 1 2)) (ha1 : 8.5 ≤ a 1)
    (ha9 : 8 ≤ a (Poly.secR 9)) {c4 : ℝ} (hc4 : 0 < c4) (hc4u : c4 ≤ 14.252) {k : ℕ}
    (hk : 9 ≤ k) :
    Poly.Cond21 5 k (a 1) (a (Poly.secR k)) (π ^ 2 - 3 / 4 * √3 * π) c4 (Poly.Ssum 5 k)
      (Poly.Nb 5 k (π ^ 2 - 3 / 4 * √3 * π) (a (Poly.secR k))) := by
  obtain ⟨hR1, hR2, hR9, ht1, ht2⟩ := Poly.trig_ge_nine hk
  have hpi := pi_pos
  have haR : a (Poly.secR 9) ≤ a (Poly.secR k) :=
    ha ⟨hR1, by linarith⟩ ⟨by linarith, by linarith⟩ hR2
  have hpl := pi_gt_d6
  have hpu := pi_lt_d6
  apply Poly.cond21_of_bounds (a10 := 8.5) (aR0 := 8) (c2u := 5.7886) (c1u := 14.252)
    (τ := 1.0435) (k0 := 9) (by norm_num) (by norm_num) (by exact_mod_cast hk)
    (by linarith) (by norm_num) ha1 Poly.c3_le Poly.c3_pos.le hc4u hc4 (Poly.Ssum_nonneg _ _)
    (Poly.Ssum_le _ _) ht1 ht2
  · push_cast; norm_num
  · push_cast
    rw [div_le_one (by norm_num)]; nlinarith
  · push_cast
    have hL : 5 * (2 * (5 - 1) * 5.7886 * 1.0435 * π ^ 2 / (6 * 9 ^ 3 * 8)) /
        (8.5 - (5 - 1) * 5.7886 / 9) ≤ (0.0116 : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hp2 : π ^ 2 ≤ 9.8697 := by nlinarith
      have e : 5 * (2 * (5 - 1) * 5.7886 * 1.0435 * π ^ 2 / (6 * 9 ^ 3 * 8)) =
          (40 * 5.7886 * 1.0435 / (6 * 729 * 8)) * π ^ 2 := by ring
      rw [e]; linarith
    have hR : (0.0127 : ℝ) ≤ (1 - (5 - 1) * 5.7886 * (1.0435 - 1) * π / 8) /
        (1.0435 * π * 14.252) := by
      rw [le_div_iff₀ (by positivity)]
      have e : (5 - 1) * 5.7886 * (1.0435 - 1) * π / 8 = (4 * 5.7886 * 0.0435 / 8) * π := by
        ring
      have e2 : (0.0127 : ℝ) * (1.0435 * π * 14.252) = (0.0127 * 1.0435 * 14.252) * π := by ring
      rw [e, e2]; norm_num; linarith
    linarith

/-- (21) for `n = 4`, `k = 8` (`W = 0`), from `a₄(sec π/8) ≥ 2.8`. -/
lemma cond21_four_eight {a1 aR : ℝ} (ha1 : 3.398 ≤ a1) (haR : 2.8 ≤ aR) :
    Poly.Cond21 4 8 a1 aR π (π ^ 2 - 3 / 4 * √3 * π) (Poly.Ssum 4 8) (Poly.Nb 4 8 π aR) := by
  obtain ⟨hR1, hR2, ht1, ht2⟩ := Poly.trig_ge_eight (le_refl 8)
  have hpi := pi_pos
  have hpu := pi_lt_d6
  have hS : Poly.Ssum 4 8 = 0 := Poly.Ssum_eq_zero_of_dvd (by norm_num)
  have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  refine ⟨by push_cast; linarith, ?_⟩
  have hW : Poly.W 4 8 π aR 0 = 0 := by simp [Poly.W]
  rw [hS, hW, mul_zero, zero_div]
  apply div_nonneg _ Poly.c3_pos.le
  have hX1 : π ≤ Poly.area 8 := by
    simp only [Poly.area]; rw [h8] at ht1 ⊢
    calc π = 8 * (π / 8) := by ring
      _ ≤ 8 * tan (π / 8) := by gcongr
  have hX2 : Poly.area 8 ≤ 1.0825 * π := by
    simp only [Poly.area]; rw [h8] at ht2 ⊢
    calc 8 * tan (π / 8) ≤ 8 * (1.0825 * (π / 8)) := by gcongr
      _ = 1.0825 * π := by ring
  have hX0 : 0 < Poly.area 8 := by linarith
  simp only [Poly.Nb]
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hX0]
  push_cast
  have : 3 * π * (Poly.area 8 - π) ≤ aR := by nlinarith
  nlinarith

/-! ### The constants -/

lemma hF00 : hF 0 0 = 1 := by simp [hF, cp_zero_zero]

lemma aF00 : aF 0 0 = π := by
  simp only [aF, zero_add, cp_one_zero, ENNReal.toReal_ofReal pi_pos.le]

lemma hF10 : hF 1 0 = π := by simp only [hF, cp_one_zero, ENNReal.toReal_ofReal pi_pos.le]

lemma aF10 : aF 1 0 = π ^ 2 - 3 / 4 * √3 * π := by rw [c3_eq]; rfl

lemma hF20 : hF 2 0 = π ^ 2 - 3 / 4 * √3 * π := by rw [c3_eq]; rfl

lemma anti_aF (m : ℕ) : AntitoneOn (fun ρ : ℝ => aF m (ρ : ℂ)) (Icc 1 2) :=
  (PrekopaLeindler.plHyp (m + 1)).mono fun _ hx => le_trans zero_le_one hx.1

lemma aF_secR9_le (m : ℕ) {k : ℕ} (hk : 9 ≤ k) :
    aF m (Poly.secR 9 : ℂ) ≤ aF m (Poly.secR k : ℂ) := by
  obtain ⟨h1, h2, -⟩ := Poly.trig_ge_nine hk
  refine p2_aF_anti PrekopaLeindler.plHyp ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact h2

/-! ### Corollary 96 (b) -/

/-- **Corollary 96 (b), `n = 4`, `k ≥ 9`, condition (21)** for the actual `a₄ = λ₃ = aF 1`,
`c₂ = π`, `c₃ = λ₃(0)`, without numerical hypotheses. -/
theorem cor96b_four_cond {k : ℕ} (hk : 9 ≤ k) :
    Poly.Cond21 4 k (aF 1 1) (aF 1 (Poly.secR k : ℂ)) (hF 1 0) (aF 1 0) (Poly.Ssum 4 k)
      (Poly.Nb 4 k (hF 1 0) (aF 1 (Poly.secR k : ℂ))) := by
  have := cond21_four (anti_aF 1) (by simpa using Poly96.aF11_ge) aF1_secR9_ge hk
  simp only [Complex.ofReal_one] at this
  rw [hF10, aF10]; exact this

/-- **Corollary 96 (b), `n = 4`, `k ≥ 9`**: `U(P_k)` is `4`-completely mixable. -/
theorem cor96b_four_uncond {k : ℕ} (hk : 9 ≤ k) :
    CompletelyMixable 4 (unifSet (poly k)) := by
  have hR : 0 < aF 1 (Poly.secR k : ℂ) := by
    linarith [aF_secR9_le 1 hk, aF1_secR9_ge]
  exact thm95 PrekopaLeindler.plHyp 1 k (by omega) hR
    (fun q _ => nu_le_Nb PrekopaLeindler.plHyp (by omega) hR q) (cor96b_four_cond hk)

/-- **Corollary 96 (b), `n = 4`, `k = 8`, condition (21)** (`W = 0`), without numerical
hypotheses. -/
theorem cor96b_four_eight_cond :
    Poly.Cond21 4 8 (aF 1 1) (aF 1 (Poly.secR 8 : ℂ)) (hF 1 0) (aF 1 0) (Poly.Ssum 4 8)
      (Poly.Nb 4 8 (hF 1 0) (aF 1 (Poly.secR 8 : ℂ))) := by
  rw [hF10, aF10]; exact cond21_four_eight Poly96.aF11_ge aF1_secR8_ge

/-- **Corollary 96 (b), `n = 4`, `k = 8`**: `U(P_8)` is `4`-completely mixable. -/
theorem cor96b_four_eight_uncond : CompletelyMixable 4 (unifSet (poly 8)) := by
  have hR : 0 < aF 1 (Poly.secR 8 : ℂ) := by linarith [aF1_secR8_ge]
  exact thm95 PrekopaLeindler.plHyp 1 8 (by norm_num) hR
    (fun q _ => nu_le_Nb PrekopaLeindler.plHyp (by norm_num) hR q) cor96b_four_eight_cond

/-- **Corollary 96 (b), `n = 5`, `k ≥ 9`, condition (21)** for the actual `a₅ = λ₄ = aF 2`,
`c₃`, `c₄ = λ₄(0)`, without numerical hypotheses. -/
theorem cor96b_five_cond {k : ℕ} (hk : 9 ≤ k) :
    Poly.Cond21 5 k (aF 2 1) (aF 2 (Poly.secR k : ℂ)) (hF 2 0) (aF 2 0) (Poly.Ssum 5 k)
      (Poly.Nb 5 k (hF 2 0) (aF 2 (Poly.secR k : ℂ))) := by
  have hc4 : 0 < aF 2 0 := by linarith [aF_le PrekopaLeindler.plHyp (m := 2) 1, aF2_one_ge]
  have := cond21_five (anti_aF 2) (by simpa using aF2_one_ge) aF2_secR9_ge hc4
    Poly96.aF20_le hk
  simp only [Complex.ofReal_one] at this
  rw [hF20]; exact this

/-- **Corollary 96 (b), `n = 5`, `k ≥ 9`**: `U(P_k)` is `5`-completely mixable. -/
theorem cor96b_five_uncond {k : ℕ} (hk : 9 ≤ k) :
    CompletelyMixable 5 (unifSet (poly k)) := by
  have hR : 0 < aF 2 (Poly.secR k : ℂ) := by
    linarith [aF_secR9_le 2 hk, aF2_secR9_ge]
  exact thm95 PrekopaLeindler.plHyp 2 k (by omega) hR
    (fun q _ => nu_le_Nb PrekopaLeindler.plHyp (by omega) hR q) (cor96b_five_cond hk)

/-! ### Corollary 96 (d) for `k ≥ 8` and `k = 3, 4, 6` -/

/-- Corollary 96 (a) for `k ≥ 8` as complete mixability. -/
theorem cor96a_ge_eight_cm {k : ℕ} (hk : 8 ≤ k) : CompletelyMixable 3 (unifSet (poly k)) := by
  obtain ⟨h1, h2, -⟩ := Poly.trig_ge_eight hk
  have hl := Poly.lens_ge_eight h1 h2
  have hR2 : Poly.secR k ≤ 2 := p2_secR_le_two (by omega)
  have aF0R : aF 0 (Poly.secR k : ℂ) = Poly.lens (Poly.secR k) :=
    aF_zero_eq_lens (by linarith) hR2
  have aF01 : aF 0 1 = Poly.lens 1 := by
    have := aF_zero_eq_lens (r := 1) zero_le_one one_le_two; simpa using this
  have hR : 0 < aF 0 (Poly.secR k : ℂ) := by rw [aF0R]; linarith
  refine thm95 PrekopaLeindler.plHyp 0 k (by omega) hR
    (fun q _ => nu_le_Nb PrekopaLeindler.plHyp (by omega) hR q) ?_
  have := Poly.cor96a_ge_eight hk (Poly.Ssum_nonneg 3 k) (Poly.Ssum_le 3 k)
  rw [aF01, aF0R, hF00, aF00]; exact this

/-- **Corollary 96 (d) for `k ≥ 8` and `k = 3, 4, 6`, without hypotheses**: every regular
polygon `P_k` with `k ≥ 8`, and the triangle, the square and the hexagon, is `n`-completely
mixable for every `n ≥ 3`. -/
theorem cor96d_noc_uncond :
    ∀ k : ℕ, (8 ≤ k ∨ k = 3 ∨ k = 4 ∨ k = 6) →
      ∀ n : ℕ, 3 ≤ n → CompletelyMixable n (unifSet (poly k)) := by
  intro k hk n hn
  rcases hk with hk | hk | hk | hk
  · have h4 : CompletelyMixable 4 (unifSet (poly k)) := by
      rcases (show k = 8 ∨ 9 ≤ k by omega) with h | h
      · subst h; exact cor96b_four_eight_uncond
      · exact cor96b_four_uncond h
    apply Poly.all_of_three_four_five (cor96a_ge_eight_cm hk) h4 _ n hn
    rcases (show k = 8 ∨ 9 ≤ k by omega) with h | h
    · subst h
      have h2 : CompletelyMixable 2 (unifSet (poly 8)) :=
        (completelyMixable_two_iff_even (by norm_num)).2 (by decide)
      exact ScaledB.completelyMixable_add_add h2 (cor96a_ge_eight_cm le_rfl)
    · exact cor96b_five_uncond h
  · subst hk; exact Poly96.tri_cm hn
  · subst hk; exact Poly96.sq_cm hn
  · subst hk; exact Poly96.hex_cm (by omega)

/-- **Corollary 96 (d) for `k ≥ 8` and `k = 3, 4, 6`, complete, without hypotheses**: for
`n ≥ 2`, `U(P_k)` is `n`-completely mixable iff `n ≥ 3` or `k` is even. -/
theorem cor96d_noc_iff_uncond {k n : ℕ} (hk : 8 ≤ k ∨ k = 3 ∨ k = 4 ∨ k = 6) (hn : 2 ≤ n) :
    CompletelyMixable n (unifSet (poly k)) ↔ 3 ≤ n ∨ Even k := by
  have hk3 : 3 ≤ k := by omega
  rcases (show n = 2 ∨ 3 ≤ n by omega) with h | h
  · subst h; rw [completelyMixable_two_iff_even hk3]; simp
  · exact ⟨fun _ => Or.inl h, fun _ => cor96d_noc_uncond k hk n h⟩

end Mixes.PolyNum
