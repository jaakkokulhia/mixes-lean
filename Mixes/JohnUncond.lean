import Mixes.John
import Mixes.LLTB
import Mixes.Thm113B
import Mixes.AsymBridge

/-!
# Corollaries 105, 114 and 131 without John's theorem as a hypothesis

`John.johnThm` proves `Large.JohnThm E` for every finite-dimensional real inner product space,
so the hypothesis `hJ` of `LLTB.cor105_full`, `Thm113B.cor114'` and `AsymBridge.cor_body_b` is
discharged:

* `cor105_uncond`: Corollary 105 (`lg:cor:uniform`) with only `SchauderFPT`;
* `cor114_uncond`: Corollary 114 (`jl:cor:density`) with only `TychonoffFP`;
* `cor131_uncond`: Corollary 131 (`as:cor:body`) with no hypothesis, for `n ≥ N*_d`;
  `cor131_two`, `cor131_three`: the values `N*_2 = 579`, `N*_3 = 27548`.
-/

open MeasureTheory Real RealInnerProductSpace Filter Topology

namespace Mixes.JohnUncond

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Corollary 105** (`lg:cor:uniform`) with Schauder's fixed point theorem as the only
hypothesis: in dimension `d ≥ 1` there is `N_d` such that the uniform distribution on every
convex body is `n`-completely mixable for every `n ≥ N_d`. -/
theorem cor105_uncond (hS : LLTB.SchauderFPT.{u}) (hd : 0 < Module.finrank ℝ E) :
    ∃ N : ℕ, ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      ∀ n, N ≤ n → CompletelyMixable n (unifSet K) :=
  LLTB.cor105_full (John.johnThm E) hS hd

open Mixes.Large in
/-- **Corollary 114** (`jl:cor:density`) with Tychonoff's fixed point theorem as the only
hypothesis (statement of `Thm113B.cor114'` without `JohnThm`). -/
theorem cor114_uncond (hS : Thm113B.TychonoffFP.{u}) (hd : 0 < Module.finrank ℝ E) {A Λ : ℝ}
    (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) :
    ∃ N : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ (K : Set E) (g : E → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      Measurable g → (∀ y ∉ K, g y = 0) → ∫ y, g y = 1 →
      (∀ y ∈ K, exp (-A) ≤ volume.real K * g y) → (∀ y ∈ K, volume.real K * g y ≤ exp A) →
      (∀ x ∈ K, ∀ y ∈ K, |log (g x) - log (g y)| ≤ Λ / Metric.diam K * dist x y) →
      ∀ m : ℕ, N ≤ m + 1 → ∃ φ : E → ℝ, (∀ y ∈ K, |φ y| ≤ ε (m + 1)) ∧
        IsCompleteMix (m + 1) (densMeas g)
          (condMeas (lebT m (((m + 1 : ℕ) : ℝ) • meanD g)) fun _ => tiltD g φ) :=
  Thm113B.cor114' hS (John.johnThm E) hd hA hΛ

open Mixes.AsymGeneral in
/-- **Corollary 131** (`as:cor:body`) with no hypothesis: for `d ≥ 2` the uniform distribution
on every convex body in `ℝ^d` is `n`-completely mixable for every `n ≥ N*_d`. -/
theorem cor131_uncond {d : ℕ} (hd : 2 ≤ d) :
    ∀ K : Set (Rd d), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      ∀ n, Nstar d ≤ n → CompletelyMixable n (unifSet K) :=
  AsymBridge.cor_body_b hd (John.johnThm (Rd d))

open Mixes.AsymGeneral in
/-- **Corollary 131**, `d = 2`: every convex body in the plane, `n ≥ N*_2 = 579`. -/
theorem cor131_two :
    ∀ K : Set (Rd 2), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      ∀ n, 579 ≤ n → CompletelyMixable n (unifSet K) := by
  have h := cor131_uncond (le_refl 2)
  rw [Nstar_two] at h
  exact h

open Mixes.AsymGeneral in
/-- **Corollary 131**, `d = 3`: every convex body in space, `n ≥ N*_3 = 27548`. -/
theorem cor131_three :
    ∀ K : Set (Rd 3), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      ∀ n, 27548 ≤ n → CompletelyMixable n (unifSet K) := by
  have h := cor131_uncond (by norm_num : 2 ≤ 3)
  rw [Nstar_three] at h
  exact h

end Mixes.JohnUncond
