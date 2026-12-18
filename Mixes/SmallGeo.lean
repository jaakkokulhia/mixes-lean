import Mixes.Cone
import Mixes.Reduce
import Mixes.Bodies
import Mixes.Room
import Mixes.Large
import Mixes.Scaled
import Mixes.Bipyr

/-!
# Small geometric statements: Remark 47, Proposition 71 (b), Remark 85, Lemma 89

* `cm_two_iff_symm` (**Remark 47**): for a convex body `K`, `U(K)` is `2`-completely mixable if
  and only if `K` is centrally symmetric. The key step, `eq_of_unifSet_eq`: two convex bodies with
  the same uniform distribution are equal (each is the closure of its interior). The second
  paragraph of the remark (the cyclic affine map of a simplex) is `ScaledB.rem81_cyclic`.
* `reduce_b` (**Proposition 71 (b)**, the statement of Wang): Open Problem 5 holds in every
  dimension if and only if `U(K)` is `(d + 1)`-completely mixable for every convex body
  `K ⊂ ℝ^d`, by the bodies `K × [0, 1]^j`.
* `asym_of_cm`, `asym_of_scaling` (**Remark 85**): `n`-complete mixability of `U(K)` forces
  `as(K) ≤ n - 1`, and the scaling property with constant `m` forces `as(K) ≤ m - 1`, where
  `as(K)` is Minkowski's measure of asymmetry about the centroid; both follow from the general
  `asymLE_of_jointlyMixable` (a joint mix of `t i + λ i K` with some `λ j = 1` forces
  `as(K) ≤ ∑ λ - 1`), which projects with a linear functional and uses `Scaled.thm73a_core`.
* `ball_cent`, `room_cent` (**Lemma 89** at the centroid): the centroid of a convex body is an
  interior point, so `Room.room` holds about the centroid without the ball hypothesis.
-/

open MeasureTheory Set Metric

set_option linter.unusedSectionVars false

noncomputable section

namespace Mixes.SmallGeo

/-! ## Convex bodies that agree up to a null set -/

section Body

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex set `K` with nonempty interior meets every open set `o` around a point of `K` in a
set of positive measure, for every measure that charges nonempty open sets. -/
theorem measure_open_inter_pos [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {K : Set E} (hKc : Convex ℝ K) (hKi : (interior K).Nonempty) {o : Set E} (ho : IsOpen o)
    {x : E} (hxo : x ∈ o) (hxK : x ∈ K) : 0 < μ (o ∩ K) := by
  have hx : x ∈ closure (interior K) := by
    rw [hKc.closure_interior_eq_closure_of_nonempty_interior hKi]; exact subset_closure hxK
  obtain ⟨y, hyo, hyi⟩ := mem_closure_iff.1 hx o ho hxo
  calc 0 < μ (o ∩ interior K) := (ho.inter isOpen_interior).measure_pos μ ⟨y, hyo, hyi⟩
    _ ≤ μ (o ∩ K) := measure_mono (inter_subset_inter_right _ interior_subset)

/-- If a convex set `K` with nonempty interior lies in a closed set `K'` up to a null set, then
`K ⊆ K'`. -/
theorem subset_of_measure_diff_eq_zero [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {K K' : Set E} (hKc : Convex ℝ K) (hKi : (interior K).Nonempty) (hK' : IsClosed K')
    (h0 : μ (K \ K') = 0) : K ⊆ K' := by
  intro x hx
  by_contra hx'
  have := measure_open_inter_pos (μ := μ) hKc hKi hK'.isOpen_compl hx' hx
  rw [inter_comm, ← sdiff_eq] at this
  exact this.ne' h0

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- Two convex bodies with the same uniform distribution are equal. -/
theorem eq_of_unifSet_eq {K K' : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hK' : IsCompact K') (hK'c : Convex ℝ K')
    (hK'i : (interior K').Nonempty) (h : unifSet K = unifSet K') : K = K' := by
  have key : ∀ {A B : Set E}, IsCompact A → Convex ℝ A → (interior A).Nonempty →
      IsCompact B → unifSet A = unifSet B → A ⊆ B := by
    intro A B hA hAc hAi hB hAB
    apply subset_of_measure_diff_eq_zero (μ := volume) hAc hAi hB.isClosed
    have h1 : unifSet B Bᶜ = 0 := by
      rw [unifSet, smul_apply, Measure.restrict_apply hB.isClosed.measurableSet.compl,
        compl_inter_self, measure_empty, smul_zero]
    rw [← hAB, unifSet, smul_apply,
      Measure.restrict_apply hB.isClosed.measurableSet.compl, smul_eq_mul, mul_eq_zero,
      ENNReal.inv_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hA.measure_lt_top.ne
    · rwa [inter_comm, ← sdiff_eq] at h1
  exact (key hK hKc hKi hK' h).antisymm (key hK' hK'c hK'i hK h.symm)

/-! ## Remark 47 -/

/-- **Remark 47** (`s:rem:two`). For a convex body `K` (compact, convex, with nonempty interior)
in a finite-dimensional real normed space with an additive Haar measure, `U(K)` is
`2`-completely mixable if and only if `K` is centrally symmetric: `K` is invariant under the
point reflection `x ↦ 2c - x` about some `c`. -/
theorem cm_two_iff_symm {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) :
    CompletelyMixable 2 (unifSet K) ↔ ∃ c : E, AffineEquiv.pointReflection ℝ c '' K = K := by
  have h0 : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hKi).ne'
  have htop : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have := unifSet_isProb h0 htop
  set M : E →ₗ[ℝ] E := (-1 : ℝ) • LinearMap.id
  have hdet : LinearMap.det M ≠ 0 := by
    simp only [M, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ (by norm_num)
  have hM : ∀ s : E, (fun x => M x + s) = fun x => s - x := by
    intro s; funext x; simp only [M, LinearMap.smul_apply, LinearMap.id_apply]; module
  have hR : ∀ c : E, ⇑(AffineEquiv.pointReflection ℝ c) = fun x => (c + c) - x := by
    intro c; funext x
    rw [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
  have himg : ∀ s : E, (unifSet K).map (fun x => s - x) = unifSet ((fun x => s - x) '' K) := by
    intro s; have := unifSet_map_affine K hdet s; rwa [hM] at this
  rw [completelyMixable_two_iff]
  constructor
  · rintro ⟨s, hs⟩
    set c : E := (2 : ℝ)⁻¹ • s
    have hcs : c + c = s := by simp only [c]; rw [← add_smul]; norm_num
    have hφ : ⇑(AffineEquiv.pointReflection ℝ c) = fun x => s - x := by rw [hR, hcs]
    refine ⟨c, ?_⟩
    rw [hφ]
    rw [himg] at hs
    refine eq_of_unifSet_eq ?_ ?_ ?_ hK hKc hKi hs
    · exact hK.image (continuous_const.sub continuous_id)
    · have := hKc.affine_image (AffineEquiv.pointReflection ℝ c).toAffineMap
      rwa [AffineEquiv.coe_toAffineMap, hφ] at this
    · have e : (fun x => s - x) = ⇑(Homeomorph.subLeft s) := rfl
      rw [e, ← Homeomorph.image_interior]
      exact hKi.image _
  · rintro ⟨c, hc⟩
    refine ⟨c + c, ?_⟩
    rw [himg, ← hR, hc]

end Body

/-! ## Proposition 71 (b) -/

section Reduce

open Reduce

/-- Concatenation `(Fin d → ℝ) × (Fin j → ℝ) ≃ᵐ (Fin (d + j) → ℝ)`, as a measurable equivalence
that preserves volume. -/
def appendME (d j : ℕ) : (Fin d → ℝ) × (Fin j → ℝ) ≃ᵐ (Fin (d + j) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin j => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem appendME_eq (d j : ℕ) : (appendME d j).toEquiv = Fin.appendEquiv d j := by
  apply Equiv.symm_bijective.injective
  ext x i <;> simp [appendME, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft]

theorem coe_appendME (d j : ℕ) : ⇑(appendME d j) = fun p => Fin.append p.1 p.2 := by
  have := congrArg (fun e : _ ≃ _ => ⇑e) (appendME_eq d j)
  exact this

theorem measurePreserving_appendME (d j : ℕ) : MeasurePreserving (appendME d j) :=
  (volume_measurePreserving_sumPiEquivProdPi_symm _).trans
    (volume_measurePreserving_piCongrLeft _ _)

theorem append_add' {d j : ℕ} (p q : (Fin d → ℝ) × (Fin j → ℝ)) :
    Fin.append (p + q).1 (p + q).2 = Fin.append p.1 p.2 + Fin.append q.1 q.2 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem append_smul' {d j : ℕ} (a : ℝ) (p : (Fin d → ℝ) × (Fin j → ℝ)) :
    Fin.append (a • p).1 (a • p).2 = a • Fin.append p.1 p.2 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- **Proposition 71 (b)** (`o:prop:reduce`, the statement of Wang). Open Problem 5 has an
affirmative answer in every dimension (for every convex body `K ⊂ ℝ^d` and every `n ≥ d + 1`,
`U(K)` is `n`-completely mixable) if and only if `U(K)` is `(d + 1)`-completely mixable for every
`d` and every convex body `K ⊂ ℝ^d`. For `n ≥ d + 1` the body `K × [0, 1]^{n-1-d}` in `ℝ^{n-1}`
is used, with Lemma 53 (`completelyMixable_unifSet_prod_iff`). -/
theorem reduce_b : (∀ d, OP5For d (fun _ => True)) ↔
    ∀ d (K : Set (Fin d → ℝ)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
      CompletelyMixable (d + 1) (unifSet K) := by
  constructor
  · intro h d K hK hKc hKi
    exact h d K hK hKc hKi trivial (d + 1) le_rfl
  · intro h d K hK hKc hKi _ n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = d + j + 1 := ⟨n - 1 - d, by omega⟩
    set C : Set (Fin j → ℝ) := Icc 0 1 with hC
    set e := appendME d j
    have hcoe := coe_appendME d j
    have hcont : Continuous e := by rw [hcoe]; exact Fin.continuous_append d j
    have hopen : IsOpenMap e := by
      have : ⇑e = ⇑(Fin.appendHomeomorph (X := ℝ) d j) := by rw [hcoe]; rfl
      rw [this]; exact (Fin.appendHomeomorph d j).isOpenMap
    set L := e '' (K ×ˢ C)
    have hL1 : IsCompact L := (hK.prod isCompact_Icc).image hcont
    have hL2 : Convex ℝ L := by
      refine (hKc.prod (convex_Icc 0 1)).is_linear_image ⟨fun p q => ?_, fun a p => ?_⟩
      · rw [hcoe]; exact append_add' p q
      · rw [hcoe]; exact append_smul' a p
    have hL3 : (interior L).Nonempty := by
      obtain ⟨x, hx⟩ := hKi
      set U := interior K ×ˢ (univ.pi fun _ : Fin j => Ioo (0 : ℝ) 1)
      have hUo : IsOpen U :=
        isOpen_interior.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
      have hUsub : U ⊆ K ×ˢ C := prod_mono interior_subset fun y hy =>
        ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
      have hsub : e '' U ⊆ interior L := interior_maximal (image_mono hUsub) (hopen U hUo)
      exact ⟨_, hsub ⟨(x, fun _ => 1 / 2), ⟨hx, fun i _ => by norm_num⟩, rfl⟩⟩
    have hmix := h (d + j) L hL1 hL2 hL3
    have hadd : ∀ x y, e.symm (x + y) = e.symm x + e.symm y := by
      intro x y
      apply e.injective
      rw [e.apply_symm_apply, hcoe]
      simp only
      rw [append_add']
      have h1 : Fin.append (e.symm x).1 (e.symm x).2 = x := by
        have := e.apply_symm_apply x
        rw [hcoe] at this
        exact this
      have h2 : Fin.append (e.symm y).1 (e.symm y).2 = y := by
        have := e.apply_symm_apply y
        rw [hcoe] at this
        exact this
      rw [h1, h2]
    have hmix2 := Bipyr.completelyMixable_map_equiv e.symm (measurePreserving_appendME d j).symm
      hadd hmix
    have himg : e.symm '' L = K ×ˢ C := by
      simp only [L, image_image, MeasurableEquiv.symm_apply_apply, image_id']
    rw [himg] at hmix2
    have h0 : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hKi).ne'
    have htop : volume K ≠ ⊤ := hK.measure_lt_top.ne
    have hC1 : volume C = 1 := by simp [hC, Real.volume_Icc_pi]
    exact ((completelyMixable_unifSet_prod_iff h0 htop (by rw [hC1]; exact one_ne_zero)
      (by rw [hC1]; exact ENNReal.one_ne_top)).1 hmix2).1

end Reduce

/-! ## Remark 85: `as(K) ≤ n - 1` and `as(K) ≤ m - 1` -/

section Asym

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Asymmetry `0` about `c` means that every functional is constant on `K`, and then every bound
holds. -/
theorem asymLE_of_zero {K : Set E} {c : E} (h : Room.AsymLE K c 0) (a : ℝ) :
    Room.AsymLE K c a := by
  intro u x hx
  obtain ⟨_, _, h1⟩ := h u x hx
  obtain ⟨_, _, h2⟩ := h (-u) x hx
  refine ⟨x, hx, ?_⟩
  simp only [zero_mul, neg_apply] at h1 h2
  have : u x = u c := by linarith
  rw [this]; simp

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- The general form of the first claim of **Remark 85** (`g:rem:asym`): let `K` be a convex body
with centroid `c` (the mean of `U(K)`), let `λ i ≥ 0` with `λ j = 1` for some `j`, and suppose
that the `U(t i + λ i K)` are jointly mixable. Then `as(K) ≤ ∑ λ i - 1` about `c`. Proof: project
with a functional `u`, normalise `u(K)` to `[0, 1]`, and apply Theorem 73 (a)
(`Scaled.thm73a_core`). -/
theorem asymLE_of_jointlyMixable {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {n : ℕ} (t : Fin n → E) (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (j : Fin n) (hj : lam j = 1)
    (hmix : JointlyMixable fun i => (unifSet K).map (fun x => t i + lam i • x)) :
    Room.AsymLE K (Room.centroid K) (∑ i, lam i - 1) := by
  have h0 : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hKi).ne'
  have htop : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hprob := unifSet_isProb h0 htop
  set ν := unifSet K with hν
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hνK : ν Kᶜ = 0 := by
    rw [hν, unifSet, smul_apply, Measure.restrict_apply hKm.compl, compl_inter_self,
      measure_empty, smul_zero]
  have haeK : ∀ᵐ x ∂ν, x ∈ K := by rw [ae_iff]; exact hνK
  have hint : Integrable (fun x : E => x) ν := by
    rw [hν, unifSet]
    exact (continuous_id.continuousOn.integrableOn_compact hK).smul_measure
      (ENNReal.inv_ne_top.2 h0)
  intro u x0 hx0
  have hu : Measurable u := u.continuous.measurable
  obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn ⟨x0, hx0⟩ u.continuous.continuousOn
  obtain ⟨x1, hx1, hmax⟩ := hK.exists_isMaxOn ⟨x0, hx0⟩ u.continuous.continuousOn
  have hmin' : ∀ x ∈ K, u y0 ≤ u x := isMinOn_iff.1 hmin
  have hmax' : ∀ x ∈ K, u x ≤ u x1 := isMaxOn_iff.1 hmax
  refine ⟨y0, hy0, ?_⟩
  set c := Room.centroid K
  have huc : ∫ x, u x ∂ν = u c := u.integral_comp_comm hint
  have hle0 : u x0 ≤ u x1 := hmax' x0 hx0
  set S := ∑ i, lam i
  rcases eq_or_lt_of_le (hmin' x1 hx1) with hD | hD
  · -- `u` is constant on `K`
    have hconst : ∀ x ∈ K, u x = u y0 := fun x hx =>
      le_antisymm (hD ▸ hmax' x hx) (hmin' x hx)
    have hc : u c = u y0 := by
      rw [← huc, integral_congr_ae (haeK.mono fun x hx => hconst x hx)]
      simp
    rw [hc, hconst x0 hx0]; simp
  set D := u x1 - u y0
  have hDpos : 0 < D := sub_pos.2 hD
  set g : E → ℝ := fun x => (u x - u y0) / D with hgdef
  have hg : Measurable g := by fun_prop
  set F := ν.map g
  have hFprob : IsProbabilityMeasure F := inferInstance
  have hsupp : F (Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hg measurableSet_Icc.compl]
    refine measure_mono_null (fun x hx => ?_) hνK
    intro hxK; apply hx
    exact ⟨div_nonneg (sub_nonneg.2 (hmin' x hxK)) hDpos.le,
      (div_le_one hDpos).2 (by linarith [hmax' x hxK])⟩
  have hhi : ∀ ε > 0, 0 < F (Ioi (1 - ε)) := by
    intro ε hε
    rw [Measure.map_apply hg measurableSet_Ioi]
    have ho : IsOpen (g ⁻¹' Ioi (1 - ε)) := isOpen_Ioi.preimage (by fun_prop)
    have hx1o : x1 ∈ g ⁻¹' Ioi (1 - ε) := by
      have e1 : (u x1 - u y0) / D = 1 := div_self hDpos.ne'
      show 1 - ε < (u x1 - u y0) / D
      rw [e1]; linarith
    have hpos := measure_open_inter_pos (μ := volume) hKc hKi ho hx1o hx1
    rw [hν, unifSet, smul_apply, Measure.restrict_apply ho.measurableSet, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 htop) hpos.ne'
  have hmix' : JointlyMixable fun i => F.map (fun x => (0 : Fin n → ℝ) i + lam i * x) := by
    obtain ⟨P, hP, ⟨s, hs⟩, hmarg⟩ := hmix
    set T : (Fin n → E) → (Fin n → ℝ) := fun x i => (u (x i) - u (t i) - lam i * u y0) / D
    have hT : Measurable T := measurable_pi_iff.2 fun i => by fun_prop
    refine ⟨P.map T, inferInstance,
      ⟨(u s - ∑ i, (u (t i) + lam i * u y0)) / D, ?_⟩, fun i => ?_⟩
    · rw [ae_map_iff hT.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
      filter_upwards [hs] with x hx
      simp only [T]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← map_sum, hx,
        Finset.sum_add_distrib]
      ring
    · have hev : Measurable fun x : Fin n → ℝ => x i := measurable_pi_apply i
      have hlin : Measurable fun z : E => (u z - u (t i) - lam i * u y0) / D := by fun_prop
      rw [Measure.map_map hev hT]
      have e1 : (fun x : Fin n → ℝ => x i) ∘ T =
          (fun z : E => (u z - u (t i) - lam i * u y0) / D) ∘ (fun x : Fin n → E => x i) := rfl
      rw [e1, ← Measure.map_map hlin (measurable_pi_apply i), hmarg i,
        Measure.map_map hlin (by fun_prop)]
      show _ = Measure.map (fun x => (0 : Fin n → ℝ) i + lam i * x) (ν.map g)
      rw [Measure.map_map (by fun_prop) hg]
      congr 1
      funext x
      simp only [Function.comp_apply, map_add, map_smul, smul_eq_mul, Pi.zero_apply, g]
      ring
  have hcore := Scaled.thm73a_core F hsupp hhi 0 lam hlam hmix' j
  rw [hj] at hcore
  have hmean : ∫ x, x ∂F = (u c - u y0) / D := by
    show ∫ x, x ∂(ν.map g) = _
    rw [integral_map hg.aemeasurable measurable_id'.aestronglyMeasurable]
    simp only [g]
    rw [integral_div, integral_sub (u.integrable_comp hint) (integrable_const _), huc,
      integral_const]
    simp
  rw [hmean] at hcore
  have key : D ≤ (u c - u y0) * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hDpos, one_mul] at hcore; exact hcore
  have : u x1 = D + u y0 := by simp [D]
  nlinarith

/-- **Remark 85** for complete mixes, about the mean of `U(K)`: if `U(K)` is `n`-completely
mixable (`n ≥ 1`), then `as(K) ≤ n - 1`. -/
theorem asym_of_cm_centroid {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {n : ℕ} (hn : 1 ≤ n) (h : CompletelyMixable n (unifSet K)) :
    Room.AsymLE K (Room.centroid K) ((n : ℝ) - 1) := by
  have := asymLE_of_jointlyMixable hK hKc hKi (0 : Fin n → E) (fun _ => 1)
    (fun _ => zero_le_one) ⟨0, hn⟩ rfl (by
      obtain ⟨P, hP⟩ := h
      have e : (fun i : Fin n => (unifSet K).map
          (fun x => (0 : Fin n → E) i + (fun _ => (1 : ℝ)) i • x)) = fun _ => unifSet K := by
        funext i; simp
      exact ⟨P, by rw [e]; exact hP⟩)
  simpa using this

/-- **Remark 85** for the scaling property, about the mean of `U(K)`: if `U(K)` has the scaling
property with constant `m` (any real `m`), then `as(K) ≤ m - 1`. The scales are `λ₀ = 1` and
`k = ⌈S - 1⌉₊ + 1` further scales `(S - 1)/k`, where `S = max m 1`. -/
theorem asym_of_scaling_centroid {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {m : ℝ} (h : ScalingProperty (unifSet K) m) :
    Room.AsymLE K (Room.centroid K) (m - 1) := by
  set S := max m 1 with hSdef
  have hS1 : 1 ≤ S := le_max_right _ _
  have hmS : m ≤ S := le_max_left _ _
  set k : ℕ := ⌈S - 1⌉₊ + 1 with hkdef
  have hk : (0 : ℝ) < k := by positivity
  have hSk : S - 1 ≤ k := by
    have := Nat.le_ceil (S - 1)
    simp only [hkdef, Nat.cast_add, Nat.cast_one]; linarith
  set lam : Fin (k + 1) → ℝ := fun i => if i = 0 then 1 else (S - 1) / k with hlamdef
  have hlam0 : ∀ i, 0 ≤ lam i := by
    intro i; simp only [lam]; split_ifs
    · norm_num
    · exact div_nonneg (by linarith) hk.le
  have hlam1 : ∀ i, lam i ≤ 1 := by
    intro i; simp only [lam]; split_ifs
    · norm_num
    · exact (div_le_one hk).2 hSk
  have hsum : ∑ i, lam i = S := by
    rw [Fin.sum_univ_succ]
    simp only [lam, Fin.succ_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hlamS : ∀ i, m * lam i ≤ ∑ i, lam i := by
    intro i
    rw [hsum]
    rcases le_or_gt 0 m with hm | hm
    · nlinarith [hlam0 i, hlam1 i]
    · nlinarith [hlam0 i]
  obtain ⟨Φ, -, hmix⟩ := h (k + 1) (by omega)
  have hJ := hmix lam 0 hlam0 ⟨0, by simp [lam]⟩ hlamS
  have hA := asymLE_of_jointlyMixable hK hKc hKi 0 lam hlam0 0 (by simp [lam]) ⟨_, hJ⟩
  rw [hsum] at hA
  rcases le_or_gt 1 m with hm | hm
  · rwa [hSdef, max_eq_left hm] at hA
  · rw [hSdef, max_eq_right hm.le, sub_self] at hA
    exact asymLE_of_zero hA _

end Asym

/-! ## Remark 85 and Lemma 89 at the centroid `Large.cent` -/

section Centroid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Remark 85** (`g:rem:asym`), `n ≥ 1 + as(K)`: if `U(K)` is `n`-completely mixable, `n ≥ 1`,
for a convex body `K`, then `as(K) ≤ n - 1` about the centroid `cent K`. -/
theorem asym_of_cm {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {n : ℕ} (hn : 1 ≤ n) (h : CompletelyMixable n (unifSet K)) :
    Room.AsymLE K (Large.cent K) ((n : ℝ) - 1) := by
  rw [Large.cent_eq_integral_unifSet]
  exact asym_of_cm_centroid hK hKc hKi hn h

/-- **Remark 85** (`g:rem:asym`), `m ≥ 1 + as(K)`: if `U(K)` has the scaling property with
constant `m`, for a convex body `K`, then `as(K) ≤ m - 1` about the centroid `cent K`. -/
theorem asym_of_scaling {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {m : ℝ} (h : ScalingProperty (unifSet K) m) :
    Room.AsymLE K (Large.cent K) (m - 1) := by
  rw [Large.cent_eq_integral_unifSet]
  exact asym_of_scaling_centroid hK hKc hKi h

/-- Remarks 47 and 85 together (the case `n = 2`): a centrally symmetric convex body has
`as(K) ≤ 1` about its centroid. -/
theorem asym_le_one_of_symm {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {c : E} (hc : AffineEquiv.pointReflection ℝ c '' K = K) :
    Room.AsymLE K (Large.cent K) 1 := by
  have := asym_of_cm hK hKc hKi (n := 2) (by norm_num)
    ((cm_two_iff_symm hK hKc hKi).2 ⟨c, hc⟩)
  norm_num at this
  exact this

/-- **Lemma 89**, the interior point: the centroid of a convex body has a ball around it inside
the body (by Minkowski–Radon, `c - (z - c)/d ∈ K` for an interior point `z`, and `c` lies on the
segment from that point to `z`). -/
theorem ball_cent {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) : ∃ s > 0, closedBall (Large.cent K) s ⊆ K := by
  obtain ⟨z, hz⟩ := hKi
  obtain ⟨r, hr, hrz⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  set c := Large.cent K
  set d := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have : Subsingleton E := Module.finrank_zero_iff.1 hd
    refine ⟨1, one_pos, fun y _ => ?_⟩
    rw [Subsingleton.elim y z]; exact interior_subset hz
  have hpos : 0 < volume K := Measure.measure_pos_of_nonempty_interior _ ⟨z, hz⟩
  have hasym : Room.AsymLE K c d := Large.asymLE_cent hK hKc hpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hp := Room.reflect_mem_of_asymLE hKc hK.isClosed hdR hasym (interior_subset hz)
  refine ⟨r / 2 / (d + 1), by positivity, fun y hy => ?_⟩
  set w := z + ((d : ℝ) + 1) • (y - c)
  have hw : w ∈ K := by
    apply interior_subset; apply hrz
    rw [mem_ball, dist_eq_norm]
    have : w - z = ((d : ℝ) + 1) • (y - c) := by simp [w]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 : ((d : ℝ) + 1) * ‖y - c‖ ≤ r / 2 := by
      rw [le_div_iff₀ (by positivity)] at hy; linarith
    linarith
  have hy' : y = ((d : ℝ) / (d + 1)) • (c - (d : ℝ)⁻¹ • (z - c)) + (1 / ((d : ℝ) + 1)) • w := by
    simp only [w]
    match_scalars <;> field_simp <;> ring
  rw [hy']
  exact hKc hp hw (by positivity) (by positivity) (by field_simp)

/-- **Lemma 89** (`st:lem:room`) about the centroid, without the ball hypothesis of `Room.room`:
let `n ≥ 3`, let `K` be a convex body with `as(K) ≤ a < n - 1` about its centroid `c = cent K`.
There are `ρ₀ > 0` and `α > 0` such that for `0 < ρ ≤ ρ₀` and every `p ∈ K + ρ₀B`, the point
`c - (p - c)/(n - 1)` lies in the interior of `K_{2ρ}`, and the set of `(x₂, …, x_{n-1})` with
all `xᵢ ∈ K_{2ρ}` and `nc - p - x₂ - ⋯ - x_{n-1} ∈ K_{2ρ}` has `μ^{n-2}`-measure at least `α`. -/
theorem room_cent {n : ℕ} (hn : 3 ≤ n) {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKi : (interior K).Nonempty) {a : ℝ} (ha : 0 < a) (han : a < n - 1)
    (hasym : Room.AsymLE K (Large.cent K) a) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ ρ₀ > 0, ∃ α : ENNReal, 0 < α ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ p : E,
      (∃ x ∈ K, dist p x ≤ ρ₀) →
      Large.cent K - ((n : ℝ) - 1)⁻¹ • (p - Large.cent K) ∈
        interior (Room.innerBody K (2 * ρ)) ∧
      α ≤ Measure.pi (fun _ : Fin (n - 2) => μ)
        {y | (∀ i, y i ∈ Room.innerBody K (2 * ρ)) ∧
          (n : ℝ) • Large.cent K - p - ∑ i, y i ∈ Room.innerBody K (2 * ρ)} := by
  obtain ⟨s, hs, hball⟩ := ball_cent hK hKc hKi
  exact Room.room hn hKc hK.isClosed hs hball ha han hasym μ

/-- **Lemma 89** about the centroid for `n ≥ d + 2`, `d = dim E ≥ 1`, with neither the ball nor
the asymmetry hypothesis (Minkowski–Radon, `Large.asymLE_cent`, gives `as(K) ≤ d < n - 1`). -/
theorem room_cent_dim {n : ℕ} (hd : 0 < Module.finrank ℝ E) (hn : Module.finrank ℝ E + 2 ≤ n)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (hKi : (interior K).Nonempty)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ ρ₀ > 0, ∃ α : ENNReal, 0 < α ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ p : E,
      (∃ x ∈ K, dist p x ≤ ρ₀) →
      Large.cent K - ((n : ℝ) - 1)⁻¹ • (p - Large.cent K) ∈
        interior (Room.innerBody K (2 * ρ)) ∧
      α ≤ Measure.pi (fun _ : Fin (n - 2) => μ)
        {y | (∀ i, y i ∈ Room.innerBody K (2 * ρ)) ∧
          (n : ℝ) • Large.cent K - p - ∑ i, y i ∈ Room.innerBody K (2 * ρ)} := by
  have hpos : 0 < volume K := Measure.measure_pos_of_nonempty_interior _ hKi
  have hlt : (Module.finrank ℝ E : ℝ) < n - 1 := by
    have : ((Module.finrank ℝ E + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  exact room_cent (by omega) hK hKc hKi (by exact_mod_cast hd) hlt
    (Large.asymLE_cent hK hKc hpos) μ

end Centroid

end Mixes.SmallGeo
