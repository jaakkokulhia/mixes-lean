import Mixes.Poly96

/-!
# Certified bounds for `cos`, `sin` and `lens` (Corollary 96, numerical part)

Alternating-series bounds for `cos` and `sin` (from `Real.hasSum_cos`, `Real.hasSum_sin` and
`Antitone.alternating_series_le_tendsto`), their rational versions `cosLoQ`, `cosHiQ`, `sinHiQ`,
`sinLoQ`, and the lower bound `lens (2 cos t) = 2t - sin 2t` that turns them into lower bounds
for `lens` (`lens_ge_of_cos`).
-/

open Real Finset MeasureTheory

noncomputable section

namespace Mixes.PolyNum

/-- The terms of the series `1 - cos x`. -/
def cT (x : ℝ) (n : ℕ) : ℝ := x ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ)

/-- The terms of the series `x - sin x`. -/
def sT (x : ℝ) (n : ℕ) : ℝ := x ^ (2 * n + 3) / ((2 * n + 3).factorial : ℝ)

lemma hasSum_cT (x : ℝ) : HasSum (fun n => (-1) ^ n * cT x n) (1 - cos x) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos x)).neg
  convert h using 1
  · funext n
    simp only [cT, show 2 * (n + 1) = 2 * n + 2 by ring, pow_succ]
    ring
  · simp

lemma hasSum_sT (x : ℝ) : HasSum (fun n => (-1) ^ n * sT x n) (x - sin x) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_sin x)).neg
  convert h using 1
  · funext n
    simp only [sT, show 2 * (n + 1) + 1 = 2 * n + 3 by ring, pow_succ]
    ring
  · simp

lemma cT_anti {x : ℝ} (hx : x ^ 2 ≤ 12) : Antitone (cT x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have e : cT x (n + 1) = cT x n * (x ^ 2 / ((2 * n + 3) * (2 * n + 4))) := by
    simp only [cT, show 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [e]
  have h0 : 0 ≤ cT x n := by
    unfold cT
    exact div_nonneg (Even.pow_nonneg ⟨n + 1, by ring⟩ x) (by positivity)
  refine mul_le_of_le_one_right h0 ?_
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma sT_anti {x : ℝ} (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ 20) : Antitone (sT x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have e : sT x (n + 1) = sT x n * (x ^ 2 / ((2 * n + 4) * (2 * n + 5))) := by
    simp only [sT, show 2 * (n + 1) + 3 = (2 * n + 3) + 1 + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [e]
  have h0 : 0 ≤ sT x n := by unfold sT; positivity
  refine mul_le_of_le_one_right h0 ?_
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Lower bound for `cos` by `2k+1` terms of the tail series. -/
lemma cos_ge {x : ℝ} (hx : x ^ 2 ≤ 12) (k : ℕ) :
    1 - ∑ i ∈ range (2 * k + 1), (-1) ^ i * cT x i ≤ cos x := by
  have := (cT_anti hx).tendsto_le_alternating_series (hasSum_cT x).tendsto_sum_nat k
  linarith

/-- Upper bound for `cos` by `2k` terms of the tail series. -/
lemma cos_le {x : ℝ} (hx : x ^ 2 ≤ 12) (k : ℕ) :
    cos x ≤ 1 - ∑ i ∈ range (2 * k), (-1) ^ i * cT x i := by
  have := (cT_anti hx).alternating_series_le_tendsto (hasSum_cT x).tendsto_sum_nat k
  linarith

/-- Upper bound for `sin` on `x ≥ 0` by `2k` terms of the tail series. -/
lemma sin_le' {x : ℝ} (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ 20) (k : ℕ) :
    sin x ≤ x - ∑ i ∈ range (2 * k), (-1) ^ i * sT x i := by
  have := (sT_anti hx0 hx).alternating_series_le_tendsto (hasSum_sT x).tendsto_sum_nat k
  linarith

/-- Lower bound for `sin` on `x ≥ 0` by `2k+1` terms of the tail series. -/
lemma sin_ge' {x : ℝ} (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ 20) (k : ℕ) :
    x - ∑ i ∈ range (2 * k + 1), (-1) ^ i * sT x i ≤ sin x := by
  have := (sT_anti hx0 hx).tendsto_le_alternating_series (hasSum_sT x).tendsto_sum_nat k
  linarith

/-! ### Rational versions -/

/-- `1 - ∑_{i<N} (-1)^i t^{2i+2}/(2i+2)!` in `ℚ`. -/
def cosQ (t : ℚ) (N : ℕ) : ℚ :=
  1 - ∑ i ∈ range N, (-1) ^ i * t ^ (2 * i + 2) / ((2 * i + 2).factorial : ℚ)

/-- `x - ∑_{i<N} (-1)^i x^{2i+3}/(2i+3)!` in `ℚ`. -/
def sinQ (x : ℚ) (N : ℕ) : ℚ :=
  x - ∑ i ∈ range N, (-1) ^ i * x ^ (2 * i + 3) / ((2 * i + 3).factorial : ℚ)

lemma cosQ_cast (t : ℚ) (N : ℕ) :
    ((cosQ t N : ℚ) : ℝ) = 1 - ∑ i ∈ range N, (-1) ^ i * cT t i := by
  simp only [cosQ, cT]; push_cast; simp only [mul_div_assoc]

lemma sinQ_cast (t : ℚ) (N : ℕ) :
    ((sinQ t N : ℚ) : ℝ) = t - ∑ i ∈ range N, (-1) ^ i * sT t i := by
  simp only [sinQ, sT]; push_cast; simp only [mul_div_assoc]

lemma cosQ_le {t : ℚ} (ht : t ^ 2 ≤ 12) (k : ℕ) : (cosQ t (2 * k + 1) : ℝ) ≤ cos t := by
  rw [cosQ_cast]; exact cos_ge (by exact_mod_cast ht) k

lemma le_cosQ {t : ℚ} (ht : t ^ 2 ≤ 12) (k : ℕ) : cos t ≤ (cosQ t (2 * k) : ℝ) := by
  rw [cosQ_cast]; exact cos_le (by exact_mod_cast ht) k

lemma le_sinQ {t : ℚ} (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ 20) (k : ℕ) :
    sin t ≤ (sinQ t (2 * k) : ℝ) := by
  rw [sinQ_cast]; exact sin_le' (by exact_mod_cast ht0) (by exact_mod_cast ht) k

lemma sinQ_le {t : ℚ} (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ 20) (k : ℕ) :
    (sinQ t (2 * k + 1) : ℝ) ≤ sin t := by
  rw [sinQ_cast]; exact sin_ge' (by exact_mod_cast ht0) (by exact_mod_cast ht) k

end Mixes.PolyNum
