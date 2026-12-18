import Mixes.LatticeBridge

/-!
# Remark `lt:rem:necessary`: the searches on consecutive integers, basic part

Remark `lt:rem:necessary` (closing claim) and the computation for it in Section
`sec:computations`. A law with masses `w x / den` at the points `0, …, N` is
`lawL N den w` (the masses as a list `w`). This file gives two certificate checks in
natural numbers and proves them sound:

* `mixCheck`: weights of a convex combination of count vectors (Lemma `lt:lem:count`),
  which prove `n`-complete mixability (`mixable_of_mixCheck`);
* `peakCheck`: the condition of Lemma `nc:lem:peak` for one set `I`, with the sums of points
  of `I` computed by `reach`; `peakCond_iff` shows that it decides `PeakCond` exactly;
* `farkasCheck`: a linear function nonnegative on all count vectors and negative on the
  masses, which proves that the law is not `n`-completely mixable.

It also enumerates the laws of the searches (`comp`, `cases1`) and proves the enumeration
complete (`mem_comp`).
-/

open MeasureTheory Finset

noncomputable section

namespace Mixes.LatticeSearch

open Mixes Mixes.LatticeLarge Mixes.NormAtom

/-! ### Reachable sums -/

/-- `reach N p m s`: `s` is the sum of `m` points `x ≤ N` with `p x`. -/
def reach (N : ℕ) (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => s == 0
  | m + 1, s => (List.range (N + 1)).any fun x => p x && decide (x ≤ s) && reach N p m (s - x)

theorem reach_iff (N : ℕ) (p : ℕ → Bool) : ∀ (m s : ℕ), reach N p m s = true ↔
    ∃ t : Fin m → ℕ, (∀ j, t j ≤ N ∧ p (t j) = true) ∧ ∑ j, t j = s
  | 0, s => by
    simp only [reach, beq_iff_eq, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, fun j => j.elim0, rfl⟩
    · rintro ⟨_, _, h⟩; exact h.symm
  | m + 1, s => by
    simp only [reach, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, ⟨hp, hxs⟩, hr⟩
      obtain ⟨t, ht, hts⟩ := (reach_iff N p m (s - x)).1 hr
      refine ⟨Fin.cons x t, fun j => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact ⟨Nat.lt_succ_iff.1 hx, hp⟩
        · simpa using ht j
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    · rintro ⟨t, ht, hts⟩
      rw [Fin.sum_univ_succ] at hts
      refine ⟨t 0, Nat.lt_succ_iff.2 (ht 0).1, ⟨(ht 0).2, by omega⟩, ?_⟩
      exact (reach_iff N p m (s - t 0)).2 ⟨fun j => t j.succ, fun j => ht _,
        show ∑ j : Fin m, t j.succ = s - t 0 by omega⟩

/-! ### Sets of points -/

/-- The points `i ≤ N` with `p i`. -/
def finOf (N : ℕ) (p : ℕ → Bool) : Finset (Fin (N + 1)) := univ.filter fun i => p i = true

lemma mem_ptSet {N : ℕ} {p : ℕ → Bool} {x : ℝ} :
    x ∈ ((finOf N p).image (ptVal N) : Set ℝ) ↔ ∃ k : ℕ, k ≤ N ∧ p k = true ∧ (k : ℝ) = x := by
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, finOf, Finset.mem_filter,
    Finset.mem_univ, true_and, ptVal]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, Nat.lt_succ_iff.1 i.2, hi, rfl⟩
  · rintro ⟨k, hk, hp, rfl⟩; exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, hp, rfl⟩

lemma ptVal_mem_ptSet {N : ℕ} {p : ℕ → Bool} (i : Fin (N + 1)) :
    ptVal N i ∈ ((finOf N p).image (ptVal N) : Set ℝ) ↔ p i = true := by
  rw [mem_ptSet]
  constructor
  · rintro ⟨k, _, hp, e⟩
    have : k = (i : ℕ) := by simp only [ptVal] at e; exact_mod_cast e
    rwa [← this]
  · intro h; exact ⟨i, Nat.lt_succ_iff.1 i.2, h, rfl⟩

lemma mem_sumSet_ptSet {N : ℕ} {p : ℕ → Bool} {m : ℕ} {y : ℝ} :
    y ∈ sumSet (fun _ : Fin m => ((finOf N p).image (ptVal N) : Set ℝ)) ↔
      ∃ s : ℕ, reach N p m s = true ∧ (s : ℝ) = y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := fun j => mem_ptSet.1 (hx j)
    choose t ht hp hxt using this
    refine ⟨∑ j, t j, (reach_iff N p m _).2 ⟨t, fun j => ⟨ht j, hp j⟩, rfl⟩, ?_⟩
    push_cast; exact Finset.sum_congr rfl fun j _ => hxt j
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (reach_iff N p m s).1 hs
    exact ⟨fun j => (t j : ℝ), fun j => mem_ptSet.2 ⟨t j, (ht j).1, (ht j).2, rfl⟩,
      by push_cast; rfl⟩

/-! ### Laws with masses `w x / den` -/

/-- The masses `w x / den`, `x = 0, …, N`. -/
def fOf (N den : ℕ) (w : List ℕ) : Fin (N + 1) → ℝ := fun i => (w.getD i 0 : ℝ) / den

/-- The law with the masses `w x / den` at the points `0, …, N`. -/
def lawL (N den : ℕ) (w : List ℕ) : Measure ℝ := discr (ptVal N) (fOf N den w)

/-- The sum of the first `N + 1` entries. -/
def vsum (N : ℕ) (k : List ℕ) : ℕ := ((List.range (N + 1)).map fun x => k.getD x 0).sum

/-- The first moment `∑ x k_x`. -/
def vmom (N : ℕ) (k : List ℕ) : ℕ := ((List.range (N + 1)).map fun x => x * k.getD x 0).sum

/-- The mass `∑_{x ≤ N, q x} w_x`. -/
def mass (N : ℕ) (w : List ℕ) (q : ℕ → Bool) : ℕ :=
  ((List.range (N + 1)).map fun x => if q x then w.getD x 0 else 0).sum

lemma fOf_nonneg (N den : ℕ) (w : List ℕ) (i : Fin (N + 1)) : 0 ≤ fOf N den w i := by
  unfold fOf; positivity

lemma fOf_sum {N den : ℕ} {w : List ℕ} (hden : 0 < den) (h : vsum N w = den) :
    ∑ i, fOf N den w i = 1 := by
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  unfold vsum at h
  rw [list_range_sum] at h
  simp only [fOf]
  rw [← Finset.sum_div, div_eq_one_iff_eq hd.ne']
  exact_mod_cast h

lemma mean_fOf (N den : ℕ) (w : List ℕ) :
    mean (ptVal N) (fOf N den w) = (vmom N w : ℝ) / den := by
  unfold mean fOf vmom ptVal
  rw [list_range_sum]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma nmean_eq {N n S den : ℕ} {w : List ℕ} (hden : 0 < den) (h : den * S = n * vmom N w) :
    (n : ℝ) * mean (ptVal N) (fOf N den w) = S := by
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  rw [mean_fOf, mul_div_assoc', div_eq_iff hd.ne']
  have : ((den * S : ℕ) : ℝ) = ((n * vmom N w : ℕ) : ℝ) := by rw [h]
  push_cast at this; linarith

lemma lawL_toReal (N den : ℕ) (w : List ℕ) (A : Set ℝ) (q : ℕ → Bool)
    (hq : ∀ i : Fin (N + 1), ptVal N i ∈ A ↔ q i = true) :
    ((lawL N den w) A).toReal = (mass N w q : ℝ) / den := by
  classical
  rw [lawL, discr_apply_toReal _ _ (fOf_nonneg N den w), mass, list_range_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : q i = true
  · simp [h, (hq i).2 h, fOf]
  · simp [h, show ptVal N i ∉ A from fun h' => h ((hq i).1 h')]

lemma isProb_lawL {N den : ℕ} {w : List ℕ} (hden : 0 < den) (h : vsum N w = den) :
    IsProbabilityMeasure (lawL N den w) :=
  LatticeBasic.law_isProb (fOf_nonneg N den w) (fOf_sum hden h) (ptVal N)

lemma integrable_lawL (N den : ℕ) (w : List ℕ) : Integrable id (lawL N den w) := by
  unfold lawL discr
  rw [integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_lawL (N den : ℕ) (w : List ℕ) :
    ∫ x, x ∂(lawL N den w) = mean (ptVal N) (fOf N den w) := by
  have h := integral_discr (ptVal N) (fOf N den w) (fOf_nonneg N den w) (fun x => x)
  rw [lawL, h, mean]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### The condition on peaks -/

/-- The inequality of Lemma `nc:lem:peak` in natural numbers. -/
lemma peak_ineq_iff (A B den n : ℕ) (hn : 2 ≤ n) (hden : 0 < den) :
    (A : ℝ) / den ≤ 1 - 2 / n + (B : ℝ) / den ↔ n * A ≤ (n - 2) * den + n * B := by
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : (1 - 2 / (n : ℝ) + B / den) - A / den =
      (((n : ℝ) - 2) * den + n * B - n * A) / (n * den) := by field_simp
  rw [← sub_nonneg, e, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast [Nat.cast_sub hn]
  exact Iff.rfl

/-- The points of `J \ I` for `I = {x ≤ N : p x}` and `J = S - (n-1) I`. -/
def jOut (N n S : ℕ) (p : ℕ → Bool) (x : ℕ) : Bool :=
  !p x && decide (x ≤ S) && reach N p (n - 1) (S - x)

/-- The condition of Lemma `nc:lem:peak` for `I = {x ≤ N : p x}`, the law `w / den` and
`nμ = S`, as a Boolean. -/
def peakCheck (N n S den : ℕ) (w : List ℕ) (p : ℕ → Bool) : Bool :=
  reach N p n S || decide (n * mass N w p ≤ (n - 2) * den + n * mass N w (jOut N n S p))

/-- `peakCheck` decides the condition of Lemma `nc:lem:peak` (`PeakCond`) exactly. -/
theorem peakCond_iff {N n S den : ℕ} (w : List ℕ) (p : ℕ → Bool) (hn : 2 ≤ n) (hden : 0 < den)
    {μ : ℝ} (hS : (n : ℝ) * μ = S) :
    PeakCond n (lawL N den w) μ ((finOf N p).image (ptVal N)) ↔
      peakCheck N n S den w p = true := by
  classical
  have h1 : (n : ℝ) * μ ∈ sumSet (fun _ : Fin n => ((finOf N p).image (ptVal N) : Set ℝ)) ↔
      reach N p n S = true := by
    rw [mem_sumSet_ptSet, hS]
    constructor
    · rintro ⟨s, hs, e⟩
      have : s = S := by exact_mod_cast e
      exact this ▸ hs
    · intro h; exact ⟨S, h, rfl⟩
  have hI := lawL_toReal N den w ((finOf N p).image (ptVal N) : Set ℝ) p
    (fun i => ptVal_mem_ptSet i)
  have hJ := lawL_toReal N den w (((fun y => (n : ℝ) * μ - y) ''
    sumSet (fun _ : Fin (n - 1) => ((finOf N p).image (ptVal N) : Set ℝ))) \
      ((finOf N p).image (ptVal N) : Set ℝ)) (jOut N n S p) (fun i => by
    rw [Set.mem_sdiff, ptVal_mem_ptSet, Set.mem_image]
    simp only [jOut, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨y, hy, e⟩, hp⟩
      obtain ⟨s, hs, rfl⟩ := mem_sumSet_ptSet.1 hy
      rw [hS] at e
      have e' : (i : ℕ) + s = S := by
        simp only [ptVal] at e
        have e2 : ((i : ℕ) : ℝ) + (s : ℝ) = (S : ℝ) := by linarith
        exact_mod_cast e2
      refine ⟨⟨by simpa using hp, by omega⟩, ?_⟩
      rwa [show S - (i : ℕ) = s by omega]
    · rintro ⟨⟨hp, hiS⟩, hr⟩
      refine ⟨⟨(S - (i : ℕ) : ℕ), mem_sumSet_ptSet.2 ⟨_, hr, rfl⟩, ?_⟩, by simpa using hp⟩
      rw [hS]; simp only [ptVal]; push_cast [Nat.cast_sub hiS]; ring)
  unfold PeakCond
  rw [h1, hI, hJ, peakCheck, peak_ineq_iff _ _ _ _ hn hden]
  cases reach N p n S <;> simp

/-! ### Complete mixability from weights -/

/-- The check of weights `c` of count vectors `k` (pairs `(c, k)`): every `k` has the sum
`n` and the moment `S`, and `den ∑ c k_x = n w_x ∑ c` for every point `x`. -/
def mixCheck (N n S den : ℕ) (w : List ℕ) (L : List (ℕ × List ℕ)) : Bool :=
  L.all (fun v => vsum N v.2 == n && vmom N v.2 == S) && decide (0 < (L.map Prod.fst).sum) &&
    (List.range (N + 1)).all fun x =>
      den * (L.map fun v => v.1 * v.2.getD x 0).sum == n * w.getD x 0 * (L.map Prod.fst).sum

theorem countCond_of_mixCheck {N n S den : ℕ} {w : List ℕ} {L : List (ℕ × List ℕ)}
    (hn : 0 < n) (hden : 0 < den) (hS : (n : ℝ) * mean (ptVal N) (fOf N den w) = S)
    (h : mixCheck N n S den w L = true) : CountCond (ptVal N) (fOf N den w) n := by
  simp only [mixCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < den := by exact_mod_cast hden
  set D := (L.map Prod.fst).sum with hD
  have hDR : (0 : ℝ) < D := by exact_mod_cast h2
  unfold CountCond
  rw [hS]
  let kv : ℕ × List ℕ → Fin (N + 1) → ℕ := fun v x => v.2.getD x 0
  have hmem : ∀ v ∈ L, natVec (kv v) ∈ countVecs (ptVal N) n S := by
    intro v hv
    obtain ⟨hs, hw⟩ := h1 v hv
    unfold vsum at hs; unfold vmom at hw
    rw [list_range_sum] at hs hw
    refine ⟨kv v, rfl, hs, ?_⟩
    have : ((∑ x : Fin (N + 1), (x : ℕ) * v.2.getD x 0 : ℕ) : ℝ) = S := by exact_mod_cast hw
    rw [← this]; push_cast; rfl
  let c : Fin L.length → ℝ := fun i => ((L.get i).1 : ℝ) / D
  let z : Fin L.length → Fin (N + 1) → ℝ := fun i => (n : ℝ)⁻¹ • natVec (kv (L.get i))
  have hsum : ∑ i, c i • z i = fOf N den w := by
    ext x
    have hx := h3 x x.2
    rw [list_sum_fin] at hx
    have hxR : ((den * ∑ i : Fin L.length, (L.get i).1 * (L.get i).2.getD x 0 : ℕ) : ℝ) =
        ((n * w.getD x 0 * D : ℕ) : ℝ) := by exact_mod_cast hx
    push_cast at hxR
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, z, natVec, kv, fOf]
    have e : ∑ i : Fin L.length, ((L.get i).1 : ℝ) / D * ((n : ℝ)⁻¹ * ((L.get i).2.getD x 0 : ℝ))
        = (∑ i : Fin L.length, ((L.get i).1 : ℝ) * ((L.get i).2.getD x 0 : ℝ)) / (D * n) := by
      rw [Finset.sum_div]; congr 1; ext i; field_simp
    rw [e, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination hxR
  rw [← hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => div_nonneg (Nat.cast_nonneg _) hDR.le) ?_
    (fun i _ => subset_convexHull ℝ _ ⟨_, hmem _ (List.get_mem L i), rfl⟩)
  rw [← Finset.sum_div, div_eq_one_iff_eq hDR.ne', hD]
  rw [list_sum_fin]; push_cast; rfl

/-- Weights that pass `mixCheck` prove `n`-complete mixability (Lemma `lt:lem:count`). -/
theorem mixable_of_mixCheck {N n S den : ℕ} {w : List ℕ} {L : List (ℕ × List ℕ)}
    (hn : 2 ≤ n) (hden : 0 < den) (hsum : vsum N w = den) (hS : den * S = n * vmom N w)
    (h : mixCheck N n S den w L = true) : CompletelyMixable n (lawL N den w) := by
  rw [lawL, LatticeBridge.lem_count (Fin (N + 1)) (ptVal N) (fOf N den w) (ptVal_inj N)
    (fOf_nonneg N den w) (fOf_sum hden hsum) n hn]
  exact countCond_of_mixCheck (by omega) hden (nmean_eq hden hS) h

/-! ### Enumeration of the laws -/

/-- The lists of length `k + 1` with entries `≥ lo` and the sum `d`, in lexicographic
order. -/
def comp (lo : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, d => if lo ≤ d then [[d]] else []
  | k + 1, d => (List.range (d + 1)).flatMap fun a =>
      if lo ≤ a then (comp lo k (d - a)).map (a :: ·) else []

/-- The enumeration `comp` is complete. -/
theorem mem_comp (lo : ℕ) : ∀ (k d : ℕ) (l : List ℕ), l.length = k + 1 → (∀ x ∈ l, lo ≤ x) →
    l.sum = d → l ∈ comp lo k d
  | _, _, [], hl, _, _ => by simp at hl
  | 0, d, [a], _, hlo, hs => by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    subst hs
    simp [comp, hlo a (by simp)]
  | 0, _, _ :: _ :: _, hl, _, _ => by simp at hl
  | k + 1, d, a :: l, hl, hlo, hs => by
    simp only [List.sum_cons] at hs
    simp only [comp, List.mem_flatMap, List.mem_range]
    refine ⟨a, by omega, ?_⟩
    simp only [hlo a (by simp), ↓reduceIte]
    exact List.mem_map.2 ⟨l, mem_comp lo k (d - a) l (by simpa using hl)
      (fun x hx => hlo x (by simp [hx])) (by omega), rfl⟩

/-- The laws of a search with one denominator: triples `(den, w, n)` with `w` positive of sum
`den` on `0, …, N`, `n ∈ ns`, and `nμ = n ∑ x w_x / den` an integer. -/
def cases1 (N den : ℕ) (ns : List ℕ) : List (ℕ × List ℕ × ℕ) :=
  (comp 1 N den).flatMap fun w =>
    (ns.filter fun n => n * vmom N w % den == 0).map fun n => (den, w, n)

/-- A certificate: weights of count vectors, or a set `I` (a list of points) for which the
condition on peaks fails. -/
inductive Cert
  | mix (L : List (ℕ × List ℕ))
  | peak (I : List ℕ)

/-- `nμ` of a case. -/
def sOf (N : ℕ) (e : ℕ × List ℕ × ℕ) : ℕ := e.2.2 * vmom N e.2.1 / e.1

/-- The check of a certificate for a case `(den, w, n)`. -/
def caseOK (N : ℕ) (e : ℕ × List ℕ × ℕ) : Cert → Bool
  | .mix L => mixCheck N e.2.2 (sOf N e) e.1 e.2.1 L
  | .peak I => !(peakCheck N e.2.2 (sOf N e) e.1 e.2.1 fun x => I.contains x)

/-- The check of a list of certificates against a list of cases, in order. -/
def checkAll (N : ℕ) : List (ℕ × List ℕ × ℕ) → List Cert → Bool
  | [], [] => true
  | e :: es, c :: cs => caseOK N e c && checkAll N es cs
  | _, _ => false

lemma checkAll_sound (N : ℕ) : ∀ (es : List (ℕ × List ℕ × ℕ)) (cs : List Cert),
    checkAll N es cs = true → ∀ e ∈ es, ∃ c, caseOK N e c = true
  | [], [], _ => by simp
  | e :: es, c :: cs, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact ⟨c, h.1⟩
    · exact checkAll_sound N es cs h.2 e' he'
  | [], _ :: _, h => by simp [checkAll] at h
  | _ :: _, [], h => by simp [checkAll] at h

/-! ### From a law given by a function to the enumeration -/

lemma getD_ofFn {N : ℕ} (w : Fin (N + 1) → ℕ) (i : Fin (N + 1)) :
    (List.ofFn w).getD i 0 = w i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [Nat.le_of_lt_succ i.2]

lemma fOf_ofFn (N den : ℕ) (w : Fin (N + 1) → ℕ) :
    fOf N den (List.ofFn w) = fun i => (w i : ℝ) / den := by
  funext i; simp only [fOf, getD_ofFn]

lemma vsum_ofFn {N : ℕ} (w : Fin (N + 1) → ℕ) : vsum N (List.ofFn w) = ∑ i, w i := by
  unfold vsum; rw [list_range_sum]
  exact Finset.sum_congr rfl fun i _ => getD_ofFn w i

lemma vmom_ofFn {N : ℕ} (w : Fin (N + 1) → ℕ) :
    vmom N (List.ofFn w) = ∑ i : Fin (N + 1), (i : ℕ) * w i := by
  unfold vmom; rw [list_range_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [getD_ofFn]

/-- The general theorem of a search: if the certificates pass, then every law with positive
masses `w / den` on `0, …, N`, `n ∈ ns` and `nμ` an integer is `n`-completely mixable or
violates the condition of Lemma `nc:lem:peak` for some set `I` of points. -/
theorem search_of_check {N den : ℕ} {ns : List ℕ} {cs : List Cert}
    (hcheck : checkAll N (cases1 N den ns) cs = true) (hden : 0 < den) (hns : ∀ n ∈ ns, 2 ≤ n)
    (w : Fin (N + 1) → ℕ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = den) {n : ℕ} (hn : n ∈ ns)
    (hint : ∃ m : ℤ, (n : ℝ) * mean (ptVal N) (fun i => (w i : ℝ) / den) = m) :
    CompletelyMixable n (discr (ptVal N) fun i => (w i : ℝ) / den) ∨
      ∃ I : Finset (Fin (N + 1)), ¬ PeakCond n (discr (ptVal N) fun i => (w i : ℝ) / den)
        (mean (ptVal N) fun i => (w i : ℝ) / den) (I.image (ptVal N)) := by
  have hn2 := hns n hn
  have hdR : (0 : ℝ) < den := by exact_mod_cast hden
  set wl := List.ofFn w with hwl
  have hlaw : discr (ptVal N) (fun i => (w i : ℝ) / den) = lawL N den wl := by
    rw [lawL, hwl, fOf_ofFn]
  have hfun : (fun i => (w i : ℝ) / den) = fOf N den wl := by rw [hwl, fOf_ofFn]
  have hvs : vsum N wl = den := by rw [hwl, vsum_ofFn, hsum]
  -- `den` divides `n ∑ x w_x`
  obtain ⟨m, hm⟩ := hint
  rw [hfun, mean_fOf] at hm
  have hm' : ((n * vmom N wl : ℕ) : ℝ) = (m : ℝ) * den := by
    push_cast; field_simp at hm; linarith
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ (m : ℝ) * den := by rw [← hm']; positivity
    exact_mod_cast nonneg_of_mul_nonneg_left this hdR
  have hdvd : n * vmom N wl = m.toNat * den := by
    have : ((n * vmom N wl : ℕ) : ℤ) = ((m.toNat * den : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg hm0]; exact_mod_cast hm'
    exact_mod_cast this
  have hmem : (den, wl, n) ∈ cases1 N den ns := by
    simp only [cases1, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
    refine ⟨wl, mem_comp 1 N den wl (by simp [hwl]) ?_ ?_, n, ⟨hn, ?_⟩, rfl⟩
    · intro x hx; rw [hwl, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact hw i
    · rw [hwl, List.sum_ofFn, hsum]
    · rw [hdvd]; simp
  have hS : den * sOf N (den, wl, n) = n * vmom N wl := by
    simp only [sOf]; rw [hdvd, Nat.mul_div_cancel _ hden]; ring
  obtain ⟨c, hc⟩ := checkAll_sound N _ cs hcheck _ hmem
  rw [hlaw, hfun]
  cases c with
  | mix L => exact Or.inl (mixable_of_mixCheck hn2 hden hvs hS hc)
  | peak I =>
    refine Or.inr ⟨finOf N fun x => I.contains x, fun h => ?_⟩
    rw [peakCond_iff wl _ hn2 hden (nmean_eq hden hS)] at h
    simp only [caseOK, Bool.not_eq_true'] at hc
    rw [h] at hc; exact absurd hc (by decide)

/-- Lemma `nc:lem:peak` for these laws: an `n`-completely mixable law satisfies the condition on
peaks for every set of points. -/
theorem peakCond_of_mixable {N den n : ℕ} (w : Fin (N + 1) → ℕ) (hn : 2 ≤ n)
    (hmix : CompletelyMixable n (discr (ptVal N) fun i => (w i : ℝ) / den))
    (I : Finset (Fin (N + 1))) :
    PeakCond n (discr (ptVal N) fun i => (w i : ℝ) / den)
      (mean (ptVal N) fun i => (w i : ℝ) / den) (I.image (ptVal N)) := by
  have hfun : (fun i => (w i : ℝ) / den) = fOf N den (List.ofFn w) := by rw [fOf_ofFn]
  rw [hfun] at hmix ⊢
  intro hs
  have h := peak_completelyMixable hn hmix (integrable_lawL N den _) (integral_lawL N den _)
    (I.image (ptVal N)).finite_toSet.isCompact (by rwa [nsmul_eq_mul])
  simpa only [nsmul_eq_mul] using h

/-! ### Not completely mixable from a linear function -/

/-- `∑_x y_x k_x` over the points `0, …, N`. -/
def zdot (N : ℕ) (y : List ℤ) (k : List ℕ) : ℤ :=
  ((List.range (N + 1)).map fun x => y.getD x 0 * (k.getD x 0 : ℤ)).sum

/-- The check of a Farkas certificate: `y · k ≥ 0` for every count vector `k` (sum `n`,
moment `S`). -/
def farkasCheck (N n S : ℕ) (y : List ℤ) : Bool :=
  (comp 0 N n).all fun k => !(vmom N k == S) || decide (0 ≤ zdot N y k)

/-- A Farkas certificate proves that the law is not `n`-completely mixable. -/
theorem not_mixable_of_farkas {N n S den : ℕ} (w : Fin (N + 1) → ℕ) (y : List ℤ) (hn : 2 ≤ n)
    (hden : 0 < den) (hsum : ∑ i, w i = den) (hS : den * S = n * ∑ i : Fin (N + 1), (i : ℕ) * w i)
    (hy : farkasCheck N n S y = true) (hf : zdot N y (List.ofFn w) < 0) :
    ¬ CompletelyMixable n (discr (ptVal N) fun i => (w i : ℝ) / den) := by
  have hfun : (fun i => (w i : ℝ) / den) = fOf N den (List.ofFn w) := by rw [fOf_ofFn]
  have hvs : vsum N (List.ofFn w) = den := by rw [vsum_ofFn, hsum]
  have hS' : den * S = n * vmom N (List.ofFn w) := by rw [vmom_ofFn, hS]
  rw [hfun, LatticeBridge.lem_count (Fin (N + 1)) (ptVal N) _ (ptVal_inj N)
    (fOf_nonneg N den _) (fOf_sum hden hvs) n hn]
  have hdR : (0 : ℝ) < den := by exact_mod_cast hden
  refine not_countCond_of_linear (fun i => (y.getD i 0 : ℝ)) ?_ ?_
  · intro k hk hm
    rw [nmean_eq hden hS'] at hm
    have hkmem : List.ofFn k ∈ comp 0 N n :=
      mem_comp 0 N n _ (by simp) (fun _ _ => Nat.zero_le _) (by rw [List.sum_ofFn, hk])
    have hmom : vmom N (List.ofFn k) = S := by
      rw [vmom_ofFn]
      have : ((∑ i : Fin (N + 1), (i : ℕ) * k i : ℕ) : ℝ) = S := by
        rw [← hm]; push_cast; rfl
      exact_mod_cast this
    simp only [farkasCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, decide_eq_true_eq] at hy
    have h0 := (hy _ hkmem).resolve_left (by simpa using hmom)
    unfold zdot at h0
    rw [list_range_sum] at h0
    have : (0 : ℝ) ≤ ((∑ x : Fin (N + 1), y.getD x 0 * ((List.ofFn k).getD x 0 : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h0
    push_cast at this
    simpa only [getD_ofFn] using this
  · unfold zdot at hf
    rw [list_range_sum] at hf
    have : ((∑ x : Fin (N + 1), y.getD x 0 * ((List.ofFn w).getD x 0 : ℤ) : ℤ) : ℝ) < 0 := by
      exact_mod_cast hf
    push_cast at this
    simp only [getD_ofFn] at this
    simp only [fOf, getD_ofFn]
    have e : ∑ i : Fin (N + 1), (y.getD i 0 : ℝ) * ((w i : ℝ) / den) =
        (∑ i : Fin (N + 1), (y.getD i 0 : ℝ) * (w i : ℝ)) / den := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact div_neg_of_neg_of_pos this hdR

end Mixes.LatticeSearch
