import Mixes.ScaledB

/-!
# Remark 47 (`s:rem:two`), the simplex: the cyclic complete mix

For `d ≥ 1` (the proof works for every `d`) and affinely independent points `v₀, …, v_d` of a
`d`-dimensional real normed space `V` (in particular of a `d`-dimensional inner product space):

* `cycA`: the affine bijection with `A vᵢ = v_{i+1 mod d+1}` (`cycA_v`), defined by
  `A x = L (x - v₀) + v₁` with the linear map `L` given on the basis `vⱼ - v₀` (`j ≠ 0`);
* `iterate_cycA`: `A^[d+1] = id`; `cycA_image`: `A` maps the simplex `conv{v₀, …, v_d}` onto
  itself; `cycA_linear_fix`: the linear part of `A` has no eigenvalue `1`;
* `orbit_sum`: `∑_{k ≤ d} A^k x = ∑ᵢ vᵢ` for every `x` (`d + 1` times the average of the
  vertices);
* `rem47_simplex`: all of these, the explicit `(d + 1)`-complete mix `(X, AX, …, A^d X)` of the
  uniform distribution on the simplex (`X` uniform), and complete mixability through
  `ScaledB.rem81_cyclic`.
-/

open MeasureTheory Set Module
open Fin.NatCast

set_option linter.unusedSectionVars false

noncomputable section

namespace Mixes.SimplexCyclic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

section Construction

variable {d : ℕ} {v : Fin (d + 1) → V} (hV : finrank ℝ V = d) (hv : AffineIndependent ℝ v)

/-- The vertices as an affine basis of `V`. -/
def basisV : AffineBasis (Fin (d + 1)) ℝ V :=
  ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hV])⟩

lemma basisV_apply (i : Fin (d + 1)) : basisV hV hv i = v i := rfl

/-- The linear part: `L (vⱼ - v₀) = v_{j+1} - v₁`. -/
def linL : V →ₗ[ℝ] V :=
  ((basisV hV hv).basisOf 0).constr ℝ fun j => v (j.1 + 1) - v 1

lemma linL_sub_zero (j : Fin (d + 1)) : linL hV hv (v j - v 0) = v (j + 1) - v 1 := by
  by_cases hj : j = 0
  · subst hj; simp
  · have h := ((basisV hV hv).basisOf 0).constr_basis ℝ (fun j => v (j.1 + 1) - v 1) ⟨j, hj⟩
    rw [AffineBasis.basisOf_apply, basisV_apply, basisV_apply, vsub_eq_sub] at h
    exact h

lemma linL_sub (i j : Fin (d + 1)) : linL hV hv (v i - v j) = v (i + 1) - v (j + 1) := by
  have e : v i - v j = (v i - v 0) - (v j - v 0) := by abel
  rw [e, map_sub, linL_sub_zero, linL_sub_zero]
  abel

/-- The map `A x = L (x - v₀) + v₁`. -/
def mapA (x : V) : V := linL hV hv (x - v 0) + v 1

lemma mapA_v (i : Fin (d + 1)) : mapA hV hv (v i) = v (i + 1) := by
  simp only [mapA, linL_sub_zero, sub_add_cancel]

lemma mapA_sub (x y : V) : mapA hV hv x - mapA hV hv y = linL hV hv (x - y) := by
  simp only [mapA, add_sub_add_right_eq_sub, ← map_sub, sub_sub_sub_cancel_right]

lemma iterate_sub (k : ℕ) (x y : V) :
    (mapA hV hv)^[k] x - (mapA hV hv)^[k] y = (linL hV hv ^ k) (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mapA_sub, ih, pow_succ',
      mul_apply_eq_comp]

lemma iterate_v (k : ℕ) (i : Fin (d + 1)) :
    (mapA hV hv)^[k] (v i) = v (i + (Nat.cast k : Fin (d + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, mapA_v, Nat.cast_succ, add_assoc]

lemma natCast_self : (Nat.cast (d + 1) : Fin (d + 1)) = 0 := by
  ext; simp

lemma linL_pow : linL hV hv ^ (d + 1) = 1 := by
  refine ((basisV hV hv).basisOf 0).ext fun j => ?_
  rw [AffineBasis.basisOf_apply, basisV_apply, basisV_apply, vsub_eq_sub, ← iterate_sub,
    iterate_v, iterate_v, natCast_self, add_zero, zero_add, one_apply_eq_self]

/-- **`A^[d+1] = id`.** -/
lemma iterate_mapA : (mapA hV hv)^[d + 1] = id := by
  funext x
  have h := iterate_sub hV hv (d + 1) x (v 0)
  rw [linL_pow, one_apply_eq_self, iterate_v, natCast_self, add_zero] at h
  simpa using h

lemma sum_v_add (j : Fin (d + 1)) : ∑ k : Fin (d + 1), v (j + k) = ∑ i, v i :=
  Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ => rfl

/-- `∑_{k ≤ d} L^k = 0`. -/
lemma sum_linL_pow : ∑ k : Fin (d + 1), linL hV hv ^ (k : ℕ) = 0 := by
  refine ((basisV hV hv).basisOf 0).ext fun j => ?_
  rw [AffineBasis.basisOf_apply, basisV_apply, basisV_apply, vsub_eq_sub, LinearMap.sum_apply,
    LinearMap.zero_apply]
  simp only [← iterate_sub, iterate_v, Fin.cast_val_eq_self, zero_add]
  rw [Finset.sum_sub_distrib, sum_v_add, sub_self]

/-- **The linear part has no eigenvalue `1`.** -/
lemma linL_fix {w : V} (hw : linL hV hv w = w) : w = 0 := by
  have hk : ∀ k : ℕ, (linL hV hv ^ k) w = w := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hw]
  have h := congrArg (fun f : V →ₗ[ℝ] V => f w) (sum_linL_pow hV hv)
  simp only [LinearMap.sum_apply, hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    LinearMap.zero_apply] at h
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at h
  exact h.resolve_left (by positivity)

/-- **The orbit sum** `∑_{k ≤ d} A^k x = ∑ᵢ vᵢ`. -/
lemma orbit_sum_mapA (x : V) : ∑ k : Fin (d + 1), (mapA hV hv)^[k] x = ∑ i, v i := by
  have e : ∀ k : Fin (d + 1), (mapA hV hv)^[k] x =
      v k + (linL hV hv ^ (k : ℕ)) (x - v 0) := fun k => by
    rw [← iterate_sub, iterate_v, zero_add, Fin.cast_val_eq_self]; abel
  simp only [e, Finset.sum_add_distrib, ← LinearMap.sum_apply, sum_linL_pow, LinearMap.zero_apply,
    add_zero]

/-- `A` as an affine map. -/
def affA : V →ᵃ[ℝ] V where
  toFun := mapA hV hv
  linear := linL hV hv
  map_vadd' p w := by
    simp only [mapA, vadd_eq_add]
    rw [add_sub_assoc, map_add, add_assoc]

lemma bijective_mapA : Function.Bijective (mapA hV hv) := by
  have h := iterate_mapA hV hv
  have hl : Function.LeftInverse (mapA hV hv)^[d] (mapA hV hv) := fun x => by
    have := congrFun h x
    rwa [Function.iterate_succ_apply] at this
  have hr : Function.RightInverse (mapA hV hv)^[d] (mapA hV hv) := fun x => by
    have := congrFun h x
    rwa [Function.iterate_succ_apply'] at this
  exact ⟨hl.injective, hr.surjective⟩

/-- **The cyclic affine bijection** of the simplex: `A vᵢ = v_{i+1 mod d+1}`. -/
def cycA : V ≃ᵃ[ℝ] V := AffineEquiv.ofBijective (φ := affA hV hv) (bijective_mapA hV hv)

lemma coe_cycA : ⇑(cycA hV hv) = mapA hV hv := rfl

lemma cycA_v (i : Fin (d + 1)) : cycA hV hv (v i) = v (i + 1) := mapA_v hV hv i

lemma iterate_cycA : (⇑(cycA hV hv))^[d + 1] = id := iterate_mapA hV hv

lemma cycA_linear_fix (w : V) (hw : (cycA hV hv).linear w = w) : w = 0 :=
  linL_fix hV hv hw

lemma cycA_image : cycA hV hv '' convexHull ℝ (range v) = convexHull ℝ (range v) := by
  have e : ⇑(cycA hV hv) = ⇑(affA hV hv) := rfl
  rw [e, AffineMap.image_convexHull, ← range_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i + 1, (mapA_v hV hv i).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - 1, ?_⟩
    show mapA hV hv (v (i - 1)) = v i
    rw [mapA_v, sub_add_cancel]

end Construction

variable [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- **Remark 47** (`s:rem:two`), the simplex. Let `v₀, …, v_d` be affinely independent points of a
`d`-dimensional real normed space `V` (for instance a `d`-dimensional inner product space), and
`S = conv{v₀, …, v_d}`. There is an affine bijection `A` of `V` with `A vᵢ = v_{i+1 mod d+1}`,
`A^[d+1] = id`, `A S = S`, whose linear part has no eigenvalue `1`, with
`X + AX + ⋯ + A^d X = v₀ + ⋯ + v_d` for every `X`; for `X ∼ U(S)`, `(X, AX, …, A^d X)` is a
`(d + 1)`-complete mix of `U(S)`, so `U(S)` is `(d + 1)`-completely mixable
(`ScaledB.rem81_cyclic`). -/
theorem rem47_simplex {d : ℕ} (hV : finrank ℝ V = d) {v : Fin (d + 1) → V}
    (hv : AffineIndependent ℝ v) :
    ∃ A : V ≃ᵃ[ℝ] V, (∀ i, A (v i) = v (i + 1)) ∧ (⇑A)^[d + 1] = id ∧
      A '' convexHull ℝ (range v) = convexHull ℝ (range v) ∧
      (∀ w, A.linear w = w → w = 0) ∧
      (∀ x, ∑ k : Fin (d + 1), (⇑A)^[k] x = ∑ i, v i) ∧
      IsCompleteMix (d + 1) (unifSet (convexHull ℝ (range v)))
        ((unifSet (convexHull ℝ (range v))).map fun x (k : Fin (d + 1)) => (⇑A)^[k] x) ∧
      CompletelyMixable (d + 1) (unifSet (convexHull ℝ (range v))) := by
  set A := cycA hV hv
  set S := convexHull ℝ (range v)
  have hSc : IsCompact S := (finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hspan : affineSpan ℝ (range v) = ⊤ :=
    hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hV])
  have hS0 : volume S ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior _
      (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hspan)).ne'
  have hSt : volume S ≠ ⊤ := hSc.measure_lt_top.ne
  have hAS : A '' S = S := cycA_image hV hv
  have hit : (⇑A)^[d + 1] = id := iterate_cycA hV hv
  have hfix : ∀ w, A.linear w = w → w = 0 := cycA_linear_fix hV hv
  have horb : ∀ x, ∑ k : Fin (d + 1), (⇑A)^[k] x = ∑ i, v i := orbit_sum_mapA hV hv
  refine ⟨A, cycA_v hV hv, hit, hAS, hfix, horb, ?_,
    ScaledB.rem81_cyclic A (Nat.succ_ne_zero d) hit hfix hSm hAS hS0 hSt⟩
  have := isProbabilityMeasure_unifSet hS0 hSt
  have hPres := measurePreserving_affine A (Nat.succ_ne_zero d) hit
  have hU : (unifSet S).map A = unifSet S :=
    map_unifSet A hPres hSm (preimage_eq_of_image_eq A.injective hAS)
  have hT : Measurable fun x (k : Fin (d + 1)) => (⇑A)^[k] x :=
    measurable_pi_iff.2 fun k => (measurable_affine A).iterate _
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 this, ⟨∑ i, v i, ?_⟩,
    fun k => ?_⟩
  · rw [ae_map_iff hT.aemeasurable (measurableSet_sum_eq_gen _)]
    exact Filter.Eventually.of_forall horb
  · rw [Measure.map_map (measurable_pi_apply k) hT]
    exact map_iterate_eq (measurable_affine A) hU k

end Mixes.SimplexCyclic
