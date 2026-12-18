import Mixes.HilbertSchmidt
/-!
# Theorem 91 and Corollary 93 without the cited compactness hypothesis

`HilbertSchmidt.hsCompact` proves `RobustB.HSCompact V` for every measurable space `V`, so the
hypothesis `hHS` of `RobustB.thm91`, `cor93a`, `cor93b` and `cor93c` is discharged here.
-/
open MeasureTheory Set Metric

noncomputable section
namespace Mixes.RobustUncond

open Room

/-- **Theorem 91** (`st:thm:open`) for `n = k + 3` (`Thm91Stmt V (k + 2)`), with the cited
compactness discharged: only the kernel step `KernelHyp V` remains as a hypothesis on the space.
Same statement as `RobustB.thm91` without `hHS`. -/
theorem thm91_uncond {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
    (hKer : RobustB.KernelHyp V) (k : ℕ) : Mixes.Robust.Thm91Stmt V (k + 2) :=
  RobustB.thm91 (HilbertSchmidt.hsCompact V) hKer k

/-- **Theorem 91** (`st:thm:open`) for `n = k + 3` in every finite-dimensional inner product
space, with no hypothesis: the kernel step is `RobustB.kernelHyp_inner` and the compactness is
`HilbertSchmidt.hsCompact`. -/
theorem thm91_inner_uncond {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (k : ℕ) : Mixes.Robust.Thm91Stmt E (k + 2) :=
  RobustB.thm91 (HilbertSchmidt.hsCompact E) RobustB.kernelHyp_inner k

/-- **Corollary 93 (a)**, unconditional: for a convex body `K₀ ⊂ ℝ²` other than a triangle that
is mapped onto itself by an affine map `A ≠ id` with `A³ = id`, there is `ε > 0` such that
`U(K)` is `3`-completely mixable for every convex body `K` with `δ(K, K₀) < 1 + ε`. -/
theorem cor93a_uncond {K0 : Set (ℝ × ℝ)} (hK0c : Convex ℝ K0)
    (hK0 : IsCompact K0) (hK0i : (interior K0).Nonempty) (hT : ¬ IsTriangle K0)
    (A : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (hm : (⇑A)^[3] = id) (hA : ∃ x, A x ≠ x)
    (hAK : A '' K0 = K0) :
    ∃ ε > 0, ∀ K : Set (ℝ × ℝ), Convex ℝ K → IsCompact K → Mixes.Robust.BMClose K K0 ε →
      CompletelyMixable 3 (unifSet K) :=
  RobustB.cor93a (HilbertSchmidt.hsCompact (ℝ × ℝ)) hK0c hK0 hK0i hT A hm hA hAK

/-- **Corollary 93 (b)**, unconditional: there is `ε > 0` such that `U(K)` is `n`-completely
mixable for every `n ≥ 3` and every convex body `K ⊂ ℂ` with `δ(K, B) < 1 + ε`, `B` the unit
disc. -/
theorem cor93b_uncond :
    ∃ ε > 0, ∀ K : Set ℂ, Convex ℝ K → IsCompact K → Mixes.Robust.BMClose K (closedBall 0 1) ε →
      ∀ n, 3 ≤ n → CompletelyMixable n (unifSet K) :=
  RobustB.cor93b (HilbertSchmidt.hsCompact ℂ)

/-- **Corollary 93 (c)**, unconditional: in every finite-dimensional inner product space of
dimension `d ≥ 2` there is `ε > 0` such that `U(K)` is `n`-completely mixable for every
`n ≥ 3` and every convex body `K` with `δ(K, B) < 1 + ε`, `B` the unit ball. -/
theorem cor93c_uncond {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (hE : 2 ≤ Module.finrank ℝ E) :
    ∃ ε > 0, ∀ K : Set E, Convex ℝ K → IsCompact K → Mixes.Robust.BMClose K (closedBall 0 1) ε →
      ∀ n, 3 ≤ n → CompletelyMixable n (unifSet K) :=
  RobustB.cor93c (HilbertSchmidt.hsCompact E) hE

end Mixes.RobustUncond
