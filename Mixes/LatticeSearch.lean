import Mixes.LatticeSearchFour
import Mixes.LatticeSearchFive

/-!
# Remark `lt:rem:necessary`: the closing claim on the searches

Remark `lt:rem:necessary` and its computation in Section `sec:computations`: on four
consecutive integers (positive masses that are multiples of `1/12`, `1/15` or `1/18`,
`n = 3, …, 6`) and on five (multiples of `1/10` or `1/12`, `n = 3, 4, 5`), every law with
`nμ` an integer that is not `n`-completely mixable violates the condition of Lemma
`nc:lem:peak` for some subset `I` of its support (`search_four`, `search_five`); together with
Lemma `nc:lem:peak` this is a characterisation (`search_four_iff`, `search_five_iff`). On six
consecutive integers it fails: `(6, 6, 1, 1, 1, 5)/20` with `n = 4` (`six_point_example`).

The certificates (weights of count vectors, Lemma `lt:lem:count`, or a set `I` with the violated
inequality) are in `LatticeSearchFour` and `LatticeSearchFive`; the kernel checks them. The numbers
of cases (`950` and `326`, counted per denominator as the program of the paper does, so that a
law whose masses are multiples of two of the denominators is counted twice) and of the cases that
are not completely mixable (`136` and `32`) are proved as well (`count_four`, `count_five`).
-/

open MeasureTheory Finset
open scoped Classical

noncomputable section

namespace Mixes.LatticeSearch

open Mixes Mixes.LatticeLarge Mixes.NormAtom

/-! ### The two searches -/

/-- **Remark `lt:rem:necessary`, four consecutive integers.** Let `den ∈ {12, 15, 18}`, let `w` be
positive integers with the sum `den` (the law `F` with the masses `w x / den` at `x = 0, 1, 2, 3`),
and let `3 ≤ n ≤ 6` with `nμ` an integer. Then `F` is `n`-completely mixable, or the condition of
Lemma `nc:lem:peak` fails for some set `I` of points of the support. -/
theorem search_four {den : ℕ} (hden : den = 12 ∨ den = 15 ∨ den = 18) (w : Fin 4 → ℕ)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = den) {n : ℕ} (hn3 : 3 ≤ n) (hn6 : n ≤ 6)
    (hint : ∃ m : ℤ, (n : ℝ) * mean (ptVal 3) (fun i => (w i : ℝ) / den) = m) :
    CompletelyMixable n (discr (ptVal 3) fun i => (w i : ℝ) / den) ∨
      ∃ I : Finset (Fin 4), ¬ PeakCond n (discr (ptVal 3) fun i => (w i : ℝ) / den)
        (mean (ptVal 3) fun i => (w i : ℝ) / den) (I.image (ptVal 3)) := by
  have hn : n ∈ [3, 4, 5, 6] := by simp; omega
  have hns : ∀ n ∈ [3, 4, 5, 6], 2 ≤ n := by decide
  rcases hden with rfl | rfl | rfl
  · exact search_of_check certs4_12_ok (by norm_num) hns w hw hsum hn hint
  · exact search_of_check certs4_15_ok (by norm_num) hns w hw hsum hn hint
  · exact search_of_check certs4_18_ok (by norm_num) hns w hw hsum hn hint

/-- **Remark `lt:rem:necessary`, five consecutive integers.** Let `den ∈ {10, 12}`, let `w` be
positive integers with the sum `den` (masses `w x / den` at `x = 0, …, 4`), and let `3 ≤ n ≤ 5`
with `nμ` an integer. Then the law is `n`-completely mixable, or the condition of Lemma
`nc:lem:peak` fails for some set `I` of points of the support. -/
theorem search_five {den : ℕ} (hden : den = 10 ∨ den = 12) (w : Fin 5 → ℕ)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = den) {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    (hint : ∃ m : ℤ, (n : ℝ) * mean (ptVal 4) (fun i => (w i : ℝ) / den) = m) :
    CompletelyMixable n (discr (ptVal 4) fun i => (w i : ℝ) / den) ∨
      ∃ I : Finset (Fin 5), ¬ PeakCond n (discr (ptVal 4) fun i => (w i : ℝ) / den)
        (mean (ptVal 4) fun i => (w i : ℝ) / den) (I.image (ptVal 4)) := by
  have hn : n ∈ [3, 4, 5] := by simp; omega
  have hns : ∀ n ∈ [3, 4, 5], 2 ≤ n := by decide
  rcases hden with rfl | rfl
  · exact search_of_check certs5_10_ok (by norm_num) hns w hw hsum hn hint
  · exact search_of_check certs5_12_ok (by norm_num) hns w hw hsum hn hint

/-- **Four consecutive integers, as a characterisation**: in the range of `search_four`, the law is
`n`-completely mixable if and only if it satisfies the condition of Lemma `nc:lem:peak` for
every subset `I` of its support. -/
theorem search_four_iff {den : ℕ} (hden : den = 12 ∨ den = 15 ∨ den = 18) (w : Fin 4 → ℕ)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = den) {n : ℕ} (hn3 : 3 ≤ n) (hn6 : n ≤ 6)
    (hint : ∃ m : ℤ, (n : ℝ) * mean (ptVal 3) (fun i => (w i : ℝ) / den) = m) :
    CompletelyMixable n (discr (ptVal 3) fun i => (w i : ℝ) / den) ↔
      ∀ I : Finset (Fin 4), PeakCond n (discr (ptVal 3) fun i => (w i : ℝ) / den)
        (mean (ptVal 3) fun i => (w i : ℝ) / den) (I.image (ptVal 3)) := by
  refine ⟨fun h I => peakCond_of_mixable w (by omega) h I, fun h => ?_⟩
  rcases search_four hden w hw hsum hn3 hn6 hint with h' | ⟨I, hI⟩
  · exact h'
  · exact absurd (h I) hI

/-- **Five consecutive integers, as a characterisation**: in the range of `search_five`, the law is
`n`-completely mixable if and only if it satisfies the condition of Lemma `nc:lem:peak` for
every subset `I` of its support. -/
theorem search_five_iff {den : ℕ} (hden : den = 10 ∨ den = 12) (w : Fin 5 → ℕ)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = den) {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    (hint : ∃ m : ℤ, (n : ℝ) * mean (ptVal 4) (fun i => (w i : ℝ) / den) = m) :
    CompletelyMixable n (discr (ptVal 4) fun i => (w i : ℝ) / den) ↔
      ∀ I : Finset (Fin 5), PeakCond n (discr (ptVal 4) fun i => (w i : ℝ) / den)
        (mean (ptVal 4) fun i => (w i : ℝ) / den) (I.image (ptVal 4)) := by
  refine ⟨fun h I => peakCond_of_mixable w (by omega) h I, fun h => ?_⟩
  rcases search_five hden w hw hsum hn3 hn5 hint with h' | ⟨I, hI⟩
  · exact h'
  · exact absurd (h I) hI

/-! ### The numbers of cases -/

/-- The certificate is a set `I`. -/
def isPeak : Cert → Bool
  | .peak _ => true
  | .mix _ => false

/-- The admissibility of the cases of a list, as a Boolean: `n ≥ 2`, `den > 0`, the masses add up
to `den`, and `den · sOf = n ∑ x w_x`. -/
def admAll (N : ℕ) (es : List (ℕ × List ℕ × ℕ)) : Bool :=
  es.all fun e => decide (2 ≤ e.2.2) && decide (0 < e.1) && vsum N e.2.1 == e.1 &&
    e.1 * sOf N e == e.2.2 * vmom N e.2.1

lemma peakCond_of_mixable_lawL {N den n : ℕ} (w : List ℕ) (hn : 2 ≤ n)
    (hmix : CompletelyMixable n (lawL N den w)) (I : Finset (Fin (N + 1))) :
    PeakCond n (lawL N den w) (mean (ptVal N) (fOf N den w)) (I.image (ptVal N)) := by
  intro hs
  have h := peak_completelyMixable hn hmix (integrable_lawL N den _) (integral_lawL N den _)
    (I.image (ptVal N)).finite_toSet.isCompact (by rwa [nsmul_eq_mul])
  simpa only [nsmul_eq_mul] using h

/-- If the certificates pass, the cases that are not completely mixable are exactly those with a
certificate of the second kind. -/
theorem count_nonmix (N : ℕ) : ∀ (es : List (ℕ × List ℕ × ℕ)) (cs : List Cert),
    checkAll N es cs = true → admAll N es = true →
    (es.filter fun e => decide (¬ CompletelyMixable e.2.2 (lawL N e.1 e.2.1))).length =
      (cs.filter isPeak).length
  | [], [], _, _ => rfl
  | e :: es, c :: cs, h, ha => by
    simp only [checkAll, Bool.and_eq_true] at h
    simp only [admAll, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
    obtain ⟨⟨⟨⟨hn, hd⟩, hv⟩, hS⟩, ha⟩ := ha
    have ih := count_nonmix N es cs h.2 (by simpa [admAll] using ha)
    have hc := h.1
    cases c with
    | mix L =>
      have hm : CompletelyMixable e.2.2 (lawL N e.1 e.2.1) :=
        mixable_of_mixCheck hn hd hv hS hc
      rw [List.filter_cons_of_neg (by simp [hm]), List.filter_cons_of_neg (by simp [isPeak])]
      exact ih
    | peak I =>
      have hm : ¬ CompletelyMixable e.2.2 (lawL N e.1 e.2.1) := by
        intro hm
        have h1 := peakCond_of_mixable_lawL e.2.1 hn hm (finOf N fun x => I.contains x)
        rw [peakCond_iff _ _ hn hd (nmean_eq hd hS)] at h1
        simp only [caseOK, Bool.not_eq_true'] at hc
        rw [h1] at hc; exact absurd hc (by decide)
      rw [List.filter_cons_of_pos (by simp [hm]), List.filter_cons_of_pos (by simp [isPeak])]
      simp only [List.length_cons, ih]
  | [], _ :: _, h, _ => by simp [checkAll] at h
  | _ :: _, [], h, _ => by simp [checkAll] at h

/-- The number of cases with `n` not completely mixable, for a list of cases with certificates. -/
def nonMix (N : ℕ) (es : List (ℕ × List ℕ × ℕ)) : ℕ :=
  (es.filter fun e => decide (¬ CompletelyMixable e.2.2 (lawL N e.1 e.2.1))).length

/-- **The numbers of the search on four consecutive integers**: `198 + 292 + 460 = 950` cases (for
the denominators `12`, `15`, `18`), of which `22 + 38 + 76 = 136` are not completely mixable. -/
theorem count_four :
    (cases1 3 12 [3, 4, 5, 6]).length = 198 ∧ (cases1 3 15 [3, 4, 5, 6]).length = 292 ∧
    (cases1 3 18 [3, 4, 5, 6]).length = 460 ∧
    nonMix 3 (cases1 3 12 [3, 4, 5, 6]) = 22 ∧ nonMix 3 (cases1 3 15 [3, 4, 5, 6]) = 38 ∧
    nonMix 3 (cases1 3 18 [3, 4, 5, 6]) = 76 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · rw [nonMix, count_nonmix 3 _ _ certs4_12_ok (by decide +kernel)]; decide +kernel
  · rw [nonMix, count_nonmix 3 _ _ certs4_15_ok (by decide +kernel)]; decide +kernel
  · rw [nonMix, count_nonmix 3 _ _ certs4_18_ok (by decide +kernel)]; decide +kernel

/-- **The numbers of the search on five consecutive integers**: `106 + 220 = 326` cases (for the
denominators `10`, `12`), of which `5 + 27 = 32` are not completely mixable. -/
theorem count_five :
    (cases1 4 10 [3, 4, 5]).length = 106 ∧ (cases1 4 12 [3, 4, 5]).length = 220 ∧
    nonMix 4 (cases1 4 10 [3, 4, 5]) = 5 ∧ nonMix 4 (cases1 4 12 [3, 4, 5]) = 27 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [nonMix, count_nonmix 4 _ _ certs5_10_ok (by decide +kernel)]; decide +kernel
  · rw [nonMix, count_nonmix 4 _ _ certs5_12_ok (by decide +kernel)]; decide +kernel

/-! ### Six consecutive integers -/

/-- Masses `20·f` of the law on `0, …, 5`. -/
def m6 : Fin 6 → ℕ := ![6, 6, 1, 1, 1, 5]

/-- The law with the masses `(6, 6, 1, 1, 1, 5)/20` on `0, …, 5`. -/
def F6 : Measure ℝ := discr (ptVal 5) fun i => (m6 i : ℝ) / 20

lemma mean6 : mean (ptVal 5) (fun i => (m6 i : ℝ) / 20) = 2 := by
  simp [mean, ptVal, m6, Fin.sum_univ_succ]; norm_num

/-- Every set of points `I` is `finOf N p` for the membership in a sublist of `0, …, N`. -/
lemma exists_sublist (N : ℕ) (I : Finset (Fin (N + 1))) :
    ∃ L ∈ (List.range (N + 1)).sublists, finOf N (fun x => L.contains x) = I := by
  refine ⟨(List.range (N + 1)).filter fun k => decide (∃ i ∈ I, (i : ℕ) = k),
    List.mem_sublists.2 List.filter_sublist, ?_⟩
  ext i
  simp only [finOf, Finset.mem_filter, Finset.mem_univ, true_and, List.contains_iff_mem,
    List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨_, j, hj, e⟩; rwa [← Fin.ext e]
  · intro hi; exact ⟨i.2, i, hi, rfl⟩

theorem peak6_check : ∀ L ∈ (List.range 6).sublists,
    peakCheck 5 4 8 20 (List.ofFn m6) (fun x => L.contains x) = true := by decide +kernel

/-- **Remark `lt:rem:necessary`, six consecutive integers.** The law with the masses
`(6, 6, 1, 1, 1, 5)/20` on `0, …, 5` (mean `2`, `4μ = 8`) is not `4`-completely mixable (a Farkas
certificate: `y = (-3, 1, 5, 9, 3, -3)` has `y · k ≥ 0` on every count vector and `y · f = -1/2`),
and it satisfies the condition of Lemma `nc:lem:peak` for every subset `I` of its support,
including the empty set and the whole support. -/
theorem six_point_example :
    mean (ptVal 5) (fun i => (m6 i : ℝ) / 20) = 2 ∧ ¬ CompletelyMixable 4 F6 ∧
      ∀ I : Finset (Fin 6), PeakCond 4 F6 (mean (ptVal 5) fun i => (m6 i : ℝ) / 20)
        (I.image (ptVal 5)) := by
  refine ⟨mean6, ?_, fun I => ?_⟩
  · exact not_mixable_of_farkas (S := 8) m6 [-3, 1, 5, 9, 3, -3] (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · obtain ⟨L, hL, rfl⟩ := exists_sublist 5 I
    have hF : F6 = lawL 5 20 (List.ofFn m6) := by rw [F6, lawL, fOf_ofFn]; rfl
    rw [hF, peakCond_iff _ _ (by norm_num) (by norm_num) (show (4 : ℝ) * _ = (8 : ℕ) by
      rw [mean6]; norm_num)]
    exact peak6_check L hL

end Mixes.LatticeSearch
