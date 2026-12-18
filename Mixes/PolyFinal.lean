import Mixes.PolySlice
import Mixes.PolyNumCap

/-!
# Corollary 96 (d), assembled

Every regular polygon `PolyB.poly k`, `k ≥ 3`, is `n`-completely mixable for every `n ≥ 3` except
the five cases `(k, n) = (5, 3), (5, 4), (7, 4), (7, 5), (7, 8)` that the paper takes from its
floating-point computation (Corollary 96 (c), not a target); and `2`-completely mixable exactly
for even `k`. Sources:

* `k = 3, 4, 6` and every `k ≥ 8`: `PolyNum.cor96d_noc_uncond` (Corollary 96 (a), (b), the
  triangle, square and hexagon, and `5 = 2 + 3` for the octagon by central symmetry);
* the pentagon, every `n ≥ 5`: `PolySlice.pentagon_ge_five` (Corollary 80 (b), Remark 81);
* the heptagon: `PolyNum.hept_cm` (`n = 3` by Corollary 96 (a), `7` by the rotation, and their
  sums) for every `n ≥ 3` except `4, 5, 8, 11`, and `n = 11` by `PolySlice.heptagon_ge_nine`;
* `n = 2`: `PolyB.completelyMixable_two_iff_even`.
-/

open MeasureTheory

namespace Mixes.PolyFinal

open PolyB

/-- The cases of Corollary 96 (d) that rest on the floating-point computation of (c). -/
def numCases : Finset (ℕ × ℕ) := {(5, 3), (5, 4), (7, 4), (7, 5), (7, 8)}

/-- **Corollary 96 (d)** (`st:cor:poly`), without the floating-point part (c): for every
`k ≥ 3` and `n ≥ 3` with `(k, n) ∉ {(5,3), (5,4), (7,4), (7,5), (7,8)}`, the uniform
distribution on the regular `k`-gon is `n`-completely mixable; and it is `2`-completely mixable
exactly when `k` is even. -/
theorem cor96d_final :
    (∀ k n : ℕ, 3 ≤ k → 3 ≤ n → (k, n) ∉ numCases →
      CompletelyMixable n (unifSet (poly k))) ∧
    (∀ k : ℕ, 3 ≤ k → (CompletelyMixable 2 (unifSet (poly k)) ↔ Even k)) := by
  refine ⟨fun k n hk hn hkn => ?_, fun k hk => completelyMixable_two_iff_even hk⟩
  simp only [numCases, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or,
    not_and] at hkn
  obtain ⟨h53, h54, h74, h75, h78⟩ := hkn
  rcases (show k = 5 ∨ k = 7 ∨ (8 ≤ k ∨ k = 3 ∨ k = 4 ∨ k = 6) by omega) with h | h | h
  · subst h
    exact PolySlice.pentagon_ge_five n (by omega)
  · subst h
    rcases (show n = 11 ∨ n ≠ 11 by omega) with h11 | h11
    · exact PolySlice.heptagon_ge_nine n (by omega)
    · exact PolyNum.hept_cm hn (h74 rfl) (h75 rfl) (h78 rfl) h11
  · exact PolyNum.cor96d_noc_uncond k h n hn

/-- **Corollary 96 (d)**, the heptagon: `U(P₇)` is `n`-completely mixable for every `n ≥ 3`
other than `4, 5, 8`. -/
theorem heptagon_cm {n : ℕ} (hn : 3 ≤ n) (h4 : n ≠ 4) (h5 : n ≠ 5) (h8 : n ≠ 8) :
    CompletelyMixable n (unifSet (poly 7)) :=
  cor96d_final.1 7 n (by norm_num) hn (by simp [numCases, h4, h5, h8])

end Mixes.PolyFinal
