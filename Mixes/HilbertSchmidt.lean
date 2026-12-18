import Mixes.RobustB
/-!
# Hilbert–Schmidt compactness

On a finite measure space `(V, μ)`, with `V` an arbitrary measurable space, an operator `T` on
`L²(μ)` whose bilinear form is `⟪T f, g⟫ = ∫ κ(x, y) f(x) g(y) d(μ ⊗ μ)` for a kernel
`κ ∈ L²(μ ⊗ μ)` is compact. This discharges the cited hypothesis `Mixes.RobustB.HSCompact`.

Route: `‖T‖ ≤ ‖κ‖₂` (Cauchy–Schwarz in `L²(μ ⊗ μ)` and `‖f ⊗ g‖₂ = ‖f‖₂ ‖g‖₂`); the kernels
represented by compact operators form a submodule `W`; its closure contains the indicators of
rectangles (rank-one operators), hence of all measurable sets (π–λ), hence all of `L²(μ ⊗ μ)`
(`Lp.induction`); compact operators are closed in the operator norm. No separability is used.
-/
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace symmDiff

set_option linter.unusedSectionVars false
noncomputable section
namespace Mixes.HilbertSchmidt

/-- A rank-one operator `x ↦ c x • v` is compact. -/
theorem isCompactOperator_smulRight {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (v : F) :
    IsCompactOperator (c.smulRight v) := by
  refine ⟨(fun t : ℝ => t • v) '' closedBall 0 ‖c‖,
    (isCompact_closedBall 0 ‖c‖).image (continuous_id.smul continuous_const), ?_⟩
  refine Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos) fun x hx => ?_
  refine ⟨c x, ?_, rfl⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  calc ‖c x‖ ≤ ‖c‖ * ‖x‖ := c.le_opNorm x
    _ ≤ ‖c‖ * 1 := by gcongr
    _ = ‖c‖ := mul_one _

lemma inner_L2 {W : Type*} [MeasurableSpace W] {ν : Measure W} (a b : Lp ℝ 2 ν) :
    ⟪a, b⟫ = ∫ z, a z * b z ∂ν := by
  rw [L2.inner_def]; congr 1; funext z; simp [mul_comm]

lemma norm_sq_L2 {W : Type*} [MeasurableSpace W] {ν : Measure W} (a : Lp ℝ 2 ν) :
    ‖a‖ ^ 2 = ∫ z, a z * a z ∂ν := by
  rw [← real_inner_self_eq_norm_sq, inner_L2]

variable {V : Type*} [MeasurableSpace V] (μ : Measure V) [IsFiniteMeasure μ]

lemma memLp_tens (f g : Lp ℝ 2 μ) :
    MemLp (fun z : V × V => f z.1 * g z.2) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : V × V => f z.1 * g z.2) (μ.prod μ) :=
    (((Lp.stronglyMeasurable f).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have := (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq
  simpa [mul_pow] using this

/-- The tensor product `f ⊗ g : (x, y) ↦ f x * g y` in `L²(μ ⊗ μ)`. -/
def tens (f g : Lp ℝ 2 μ) : Lp ℝ 2 (μ.prod μ) := (memLp_tens μ f g).toLp _

lemma tens_ae (f g : Lp ℝ 2 μ) : tens μ f g =ᵐ[μ.prod μ] fun z => f z.1 * g z.2 :=
  MemLp.coeFn_toLp _

/-- `‖f ⊗ g‖₂ = ‖f‖₂ ‖g‖₂` (Tonelli). -/
lemma norm_tens (f g : Lp ℝ 2 μ) : ‖tens μ f g‖ = ‖f‖ * ‖g‖ := by
  have h : ‖tens μ f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
    rw [mul_pow, norm_sq_L2 (tens μ f g), norm_sq_L2 f, norm_sq_L2 g,
      ← integral_prod_mul (fun x => f x * f x) (fun y => g y * g y)]
    refine integral_congr_ae ?_
    filter_upwards [tens_ae μ f g] with z hz
    simp only [hz]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- `S` is the integral operator with kernel `κ ∈ L²(μ ⊗ μ)`: `⟪S f, g⟫ = ⟪κ, f ⊗ g⟫`. -/
def Rep (S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (κ : Lp ℝ 2 (μ.prod μ)) : Prop :=
  ∀ f g, ⟪S f, g⟫ = ⟪κ, tens μ f g⟫

/-- **Hilbert–Schmidt bound**: an integral operator with kernel `κ ∈ L²(μ ⊗ μ)` has operator
norm at most `‖κ‖₂`. -/
theorem opNorm_le_of_rep {S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {κ : Lp ℝ 2 (μ.prod μ)}
    (h : Rep μ S κ) : ‖S‖ ≤ ‖κ‖ := by
  refine S.opNorm_le_bound (norm_nonneg _) fun f => ?_
  have h1 : ‖S f‖ ^ 2 ≤ ‖κ‖ * (‖f‖ * ‖S f‖) := by
    rw [← real_inner_self_eq_norm_sq, h, ← norm_tens]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (S f)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith [norm_nonneg κ, norm_nonneg f]

lemma rep_sub {S S' : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {κ κ' : Lp ℝ 2 (μ.prod μ)}
    (h : Rep μ S κ) (h' : Rep μ S' κ') : Rep μ (S - S') (κ - κ') := fun f g => by
  show ⟪S f - S' f, g⟫ = _
  rw [inner_sub_left, inner_sub_left, h, h']

/-- The kernels in `L²(μ ⊗ μ)` that are represented by a compact operator. -/
def W : Submodule ℝ (Lp ℝ 2 (μ.prod μ)) where
  carrier := {κ | ∃ S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, IsCompactOperator S ∧ Rep μ S κ}
  add_mem' := by
    rintro a b ⟨S, hS, hSa⟩ ⟨S', hS', hSb⟩
    refine ⟨S + S', hS.add hS', fun f g => ?_⟩
    show ⟪S f + S' f, g⟫ = _
    rw [inner_add_left, inner_add_left, hSa, hSb]
  zero_mem' := ⟨0, isCompactOperator_zero, fun f g => by simp⟩
  smul_mem' := by
    rintro c a ⟨S, hS, hSa⟩
    refine ⟨c • S, hS.smul c, fun f g => ?_⟩
    show ⟪c • S f, g⟫ = _
    rw [real_inner_smul_left, real_inner_smul_left, hSa]

/-- The closure of `W`. -/
abbrev Wbar : Submodule ℝ (Lp ℝ 2 (μ.prod μ)) := (W μ).topologicalClosure

/-- The indicator of a rectangle is the kernel of a rank-one operator. -/
lemma rect_mem {A B : Set V} (hA : MeasurableSet A) (hB : MeasurableSet B) (c : ℝ) :
    indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ.prod μ) _) c ∈ W μ := by
  refine ⟨(innerSL ℝ (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))).smulRight
    (indicatorConstLp 2 hB (measure_ne_top μ B) c), isCompactOperator_smulRight _ _,
    fun f g => ?_⟩
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
    L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ,
    L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ]
  have : ∫ z in A ×ˢ B, tens μ f g z ∂μ.prod μ = ∫ z in A ×ˢ B, f z.1 * g z.2 ∂μ.prod μ :=
    integral_congr_ae (ae_restrict_of_ae (tens_ae μ f g))
  rw [this, setIntegral_prod_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma ind_congr {s t : Set (V × V)} (h : s = t) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (c : ℝ) : indicatorConstLp 2 hs (measure_ne_top (μ.prod μ) s) c =
      indicatorConstLp 2 ht (measure_ne_top (μ.prod μ) t) c := by
  subst h; rfl

/-- Every indicator of a measurable set of `V × V` lies in the closure of `W` (π–λ). -/
theorem ind_mem (C : Set (V × V)) (hC : MeasurableSet C) (c : ℝ) :
    indicatorConstLp 2 hC (measure_ne_top (μ.prod μ) C) c ∈ Wbar μ := by
  refine MeasurableSpace.induction_on_inter (C := fun C hC => ∀ c : ℝ,
      indicatorConstLp 2 hC (measure_ne_top (μ.prod μ) C) c ∈ Wbar μ)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ C hC c
  · intro c
    rw [indicatorConstLp_empty]
    exact zero_mem _
  · rintro t ⟨A, hA, B, hB, rfl⟩ c
    exact (W μ).le_topologicalClosure (rect_mem μ hA hB c)
  · intro t ht ih c
    have key : indicatorConstLp 2 ht.compl (measure_ne_top (μ.prod μ) tᶜ) c =
        indicatorConstLp 2 (MeasurableSet.univ.prod MeasurableSet.univ)
          (measure_ne_top (μ.prod μ) _) c -
        indicatorConstLp 2 ht (measure_ne_top (μ.prod μ) t) c := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 (MeasurableSet.univ.prod
          MeasurableSet.univ) (measure_ne_top (μ.prod μ) _) c)
          (indicatorConstLp 2 ht (measure_ne_top (μ.prod μ) t) c),
        indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := ht.compl)
          (hμs := measure_ne_top (μ.prod μ) tᶜ) (c := c),
        indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ) (hs := ht)
          (hμs := measure_ne_top (μ.prod μ) t) (c := c),
        indicatorConstLp_coeFn (p := 2) (μ := μ.prod μ)
          (hs := MeasurableSet.univ.prod (MeasurableSet.univ : MeasurableSet (univ : Set V)))
          (hμs := measure_ne_top (μ.prod μ) _) (c := c)] with z h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
      by_cases hz : z ∈ t <;> simp [indicator, hz]
    rw [key]
    exact sub_mem ((W μ).le_topologicalClosure (rect_mem μ MeasurableSet.univ
      MeasurableSet.univ c)) (ih c)
  · intro f hdisj hfm ih c
    set t : ℕ → Set (V × V) := fun N => ⋃ i ∈ Finset.range N, f i with ht_def
    have htm : ∀ N, MeasurableSet (t N) := fun N =>
      Finset.measurableSet_biUnion _ fun i _ => hfm i
    have hmem : ∀ N, indicatorConstLp 2 (htm N) (measure_ne_top (μ.prod μ) _) c ∈ Wbar μ := by
      intro N
      induction N with
      | zero =>
        rw [ind_congr μ (s := t 0) (t := ∅) (by simp [t]) (htm 0) MeasurableSet.empty,
          indicatorConstLp_empty]
        exact zero_mem _
      | succ N ihN =>
        have hd : Disjoint (t N) (f N) := by
          simp only [t, Set.disjoint_iUnion_left]
          intro i hi
          exact hdisj (ne_of_lt (Finset.mem_range.1 hi))
        have he : t (N + 1) = t N ∪ f N := by
          simp only [t]
          rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
        rw [ind_congr μ he (htm _) ((htm N).union (hfm N)),
          indicatorConstLp_disjoint_union (htm N) (hfm N) (measure_ne_top _ _)
            (measure_ne_top _ _) hd]
        exact add_mem ihN (ih N c)
    have hmono : Monotone t := by
      intro a b hab z hz
      simp only [t, mem_iUnion, Finset.mem_range] at hz ⊢
      obtain ⟨i, hi, h⟩ := hz
      exact ⟨i, by omega, h⟩
    have hU : ⋃ N, t N = ⋃ i, f i := by
      ext z
      simp only [t, mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨N, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i + 1, i, by omega, h⟩⟩
    have hsub : ∀ N, t N ⊆ ⋃ i, f i := fun N => hU ▸ subset_iUnion t N
    have hlim := tendsto_measure_iUnion_atTop (μ := μ.prod μ) hmono
    rw [hU] at hlim
    have htend : Tendsto (fun N => (μ.prod μ) (t N ∆ ⋃ i, f i)) atTop (𝓝 0) := by
      have e : ∀ N, (μ.prod μ) (t N ∆ ⋃ i, f i) = (μ.prod μ) (⋃ i, f i) - (μ.prod μ) (t N) :=
        fun N => by
          rw [symmDiff_of_le (hsub N), measure_sdiff (hsub N) (htm N).nullMeasurableSet
            (measure_ne_top _ _)]
      simp_rw [e]
      have := ENNReal.Tendsto.sub tendsto_const_nhds hlim
        (Or.inl (measure_ne_top (μ.prod μ) (⋃ i, f i)))
      rwa [tsub_self] at this
    have hT := tendsto_indicatorConstLp_set (p := 2) (μ := μ.prod μ) (c := c)
      (hs := MeasurableSet.iUnion hfm) (hμs := measure_ne_top _ _) (ht := htm)
      (hμt := fun N => measure_ne_top _ _) ENNReal.ofNat_ne_top htend
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hT
      (Eventually.of_forall hmem)

/-- Every kernel in `L²(μ ⊗ μ)` is a limit of kernels of compact operators. -/
theorem all_mem (κ : Lp ℝ 2 (μ.prod μ)) : κ ∈ Wbar μ := by
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun κ => κ ∈ Wbar μ) ?_ ?_ ?_ κ
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact ind_mem μ s hs c
  · intro f g hf hg _ h1 h2
    exact add_mem h1 h2
  · exact Submodule.isClosed_topologicalClosure _

/-- **Hilbert–Schmidt compactness.** On a finite measure space, an operator on `L²(μ)` that is the
integral operator of a kernel `κ ∈ L²(μ ⊗ μ)` (`⟪T f, g⟫ = ⟪κ, f ⊗ g⟫`) is compact. -/
theorem compact_of_rep (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (κ : Lp ℝ 2 (μ.prod μ))
    (hT : Rep μ T κ) : IsCompactOperator T := by
  have hcl : T ∈ closure {S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ | IsCompactOperator S} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hκ : κ ∈ closure (W μ : Set (Lp ℝ 2 (μ.prod μ))) := by
      rw [← Submodule.topologicalClosure_coe]; exact all_mem μ κ
    obtain ⟨κ', hκ', hd⟩ := Metric.mem_closure_iff.1 hκ ε hε
    obtain ⟨S, hS, hSκ⟩ := hκ'
    refine ⟨S, hS, ?_⟩
    rw [dist_eq_norm] at hd ⊢
    exact lt_of_le_of_lt (opNorm_le_of_rep μ (rep_sub μ hT hSκ)) hd
  exact isClosed_setOfPred_isCompactOperator.closure_subset hcl

/-- **The cited hypothesis `HSCompact` holds** for every measurable space `V`: on a finite measure
space, an operator on `L²(μ)` whose bilinear form is `∫ k(z) f(z.1) g(z.2) d(μ ⊗ μ)` for a
measurable kernel `0 ≤ k ≤ M` (not necessarily symmetric) is compact. -/
theorem hsCompact (V : Type*) [MeasurableSpace V] : RobustB.HSCompact V := by
  intro μ hμ k hk M hkM T hT
  have hkL : MemLp k 2 (μ.prod μ) :=
    MemLp.of_bound hk.aestronglyMeasurable M (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hkM z).1]; exact (hkM z).2)
  refine compact_of_rep μ T (hkL.toLp k) fun f g => ?_
  rw [hT, inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [hkL.coeFn_toLp, tens_ae μ f g] with z h1 h2
  rw [h1, h2]

end Mixes.HilbertSchmidt
