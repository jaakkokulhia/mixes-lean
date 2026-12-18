import Mixes.Combined
import Mixes.PrekopaLeindler

/-!
# Corollary 99 with named hypotheses, and Remark 100 (`st:cor:symm`, `st:rem:symm`)

This file completes `SymmCor.lean`.

* **Brunn–Minkowski for `partD`** (`bm_min`, `bm_avg3`): the hypothesis `hBM` of
  `SymmCor.partD` holds in every finite-dimensional real normed space with an additive Haar
  measure `volume`; `partD` and `partD_plane` are restated without it.
* **The ellipsoid of maximal volume exists** (`exists_maxEllipsoid`, section `MaxEllipsoid`):
  a compact set with nonempty interior contains an ellipsoid `e + T(B)` of maximal volume, with
  `det T ≠ 0`; for a body symmetric about `c` it can be taken with centre `c`
  (`exists_maxEllipsoid_centred`).
* **Named hypotheses** `H_ball91_symm d` and `H_ball91 d` (Ball's volume-ratio theorems, with
  the value of the volume ratio of the extremal bodies) and Corollary 99(a), (d) from them:
  `partA_H`, `partA_plane_H`, `partA_space_H`, `partD_H`, `partD_plane_H`.
* **Corollary 99(c) for the three infinite families** (`cor99c_families`): simplices, cubes and
  cross-polytopes in `ℝ^d`, `d ≥ 3`, and all their affine images; `cor99c_cross_low` for the
  cross-polytopes of `ℝ³`, `ℝ⁴`, `ℝ⁵`. The classification of the regular polytopes is not
  formalised.
* **Remark 100**: `core_three_fifths`, `orbit_bound`, `no_orbit_construction`,
  `core_forces_full`.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace Mixes.SymmNamed

open SymmCor

/-! ### Task 1: the Brunn–Minkowski inequality in the form used by `partD` -/

section BM

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- In dimension `0` every nonempty set has the full volume. -/
lemma volume_le_of_finrank_zero (h0 : finrank ℝ V = 0) (X : Set V) {C : Set V}
    (hC : C.Nonempty) : volume X ≤ volume C := by
  have : Subsingleton V := Module.finrank_zero_iff.1 h0
  obtain ⟨c, hc⟩ := hC
  have hCu : C = univ := eq_univ_of_forall fun x => (Subsingleton.elim c x) ▸ hc
  rw [hCu]; exact measure_mono (subset_univ _)

/-- A linear equivalence onto `Fin m → ℝ` scales the Haar measure by a constant
`s ∈ (0, ∞)`: `|S| = s |φ(S)|` for every set `S`. -/
lemma exists_volume_scale {m : ℕ} (φ : V ≃L[ℝ] (Fin m → ℝ)) :
    ∃ s : ℝ≥0∞, s ≠ 0 ∧ ∀ S : Set V, volume S = s * volume (φ '' S) := by
  set ν : Measure (Fin m → ℝ) := (volume : Measure V).map φ
  have hν : ν = Measure.addHaarScalarFactor ν volume • volume :=
    Measure.isAddLeftInvariant_eq_smul ν volume
  have hpos := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν
    (volume : Measure (Fin m → ℝ))
  refine ⟨(Measure.addHaarScalarFactor ν volume : ℝ≥0∞), by exact_mod_cast hpos.ne',
    fun S => ?_⟩
  have e1 : ν (φ '' S) = volume S := by
    have : ν = (volume : Measure V).map φ.toHomeomorph.toMeasurableEquiv := rfl
    rw [this, MeasurableEquiv.map_apply]
    congr 1
    exact φ.injective.preimage_image S
  have e2 := congrArg (fun μ : Measure (Fin m → ℝ) => μ (φ '' S)) hν
  simp only [smul_apply] at e2
  rw [← e1, e2, ENNReal.smul_def, smul_eq_mul]

/-- **Brunn–Minkowski inequality, two sets.** For nonempty compact `X, Y` and a compact `C` that
contains `(1 - t) X + t Y`, `0 < t < 1`: `min(|X|, |Y|) ≤ |C|`. Transported from
`PrekopaLeindler.brunn_minkowski` on `Fin m → ℝ` by a linear equivalence; dimension `0`
separately. -/
theorem bm_min {X Y C : Set V} (hX : IsCompact X) (hY : IsCompact Y) (hC : IsCompact C)
    (hX0 : X.Nonempty) (hY0 : Y.Nonempty) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : ∀ x ∈ X, ∀ y ∈ Y, (1 - t) • x + t • y ∈ C) :
    min (volume X) (volume Y) ≤ volume C := by
  rcases Nat.eq_zero_or_pos (finrank ℝ V) with h0 | hpos
  · obtain ⟨x, hx⟩ := hX0
    obtain ⟨y, hy⟩ := hY0
    exact (min_le_left _ _).trans (volume_le_of_finrank_zero h0 X ⟨_, h x hx y hy⟩)
  set m := finrank ℝ V
  let φ : V ≃L[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  obtain ⟨s, -, hS⟩ := exists_volume_scale φ
  have hφc : Continuous φ := φ.continuous
  have hA := hX.image hφc
  have hB := hY.image hφc
  have hD := hC.image hφc
  have hAf := (hA.measure_lt_top (μ := volume)).ne
  have hBf := (hB.measure_lt_top (μ := volume)).ne
  have hDf := (hD.measure_lt_top (μ := volume)).ne
  have hbm := PrekopaLeindler.brunn_minkowski hpos ht hA.isClosed.measurableSet
    hB.isClosed.measurableSet hD.isClosed.measurableSet (hX0.image φ) (hY0.image φ) hAf hBf hDf
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨_, h x hx y hy, by simp only [map_add, map_smul]⟩)
  have hk : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
  set a := (volume (φ '' X)).toReal
  set b := (volume (φ '' Y)).toReal
  set c := (volume (φ '' C)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  obtain ⟨t0, t1⟩ := ht
  have key : a ≤ c ∨ b ≤ c := by
    rcases le_total a b with hab | hab
    · left
      have h1 : a ^ (m : ℝ)⁻¹ ≤ b ^ (m : ℝ)⁻¹ := Real.rpow_le_rpow ha hab hk.le
      have h2 : a ^ (m : ℝ)⁻¹ ≤ c ^ (m : ℝ)⁻¹ := by nlinarith
      exact (Real.rpow_le_rpow_iff ha hc hk).1 h2
    · right
      have h1 : b ^ (m : ℝ)⁻¹ ≤ a ^ (m : ℝ)⁻¹ := Real.rpow_le_rpow hb hab hk.le
      have h2 : b ^ (m : ℝ)⁻¹ ≤ c ^ (m : ℝ)⁻¹ := by nlinarith
      exact (Real.rpow_le_rpow_iff hb hc hk).1 h2
  rw [hS X, hS Y, hS C]
  rcases key with h1 | h1
  · have h2 := (ENNReal.toReal_le_toReal hAf hDf).1 h1
    refine (min_le_left _ _).trans ?_
    gcongr
  · have h2 := (ENNReal.toReal_le_toReal hBf hDf).1 h1
    refine (min_le_right _ _).trans ?_
    gcongr

/-- **The hypothesis `hBM` of `SymmCor.partD`**: for nonempty compact `X, Y, Z`,
`min(|X|, |Y|, |Z|) ≤ |(X + Y + Z)/3|`, in two steps `W = (X + Y)/2` and
`(X + Y + Z)/3 = (2/3) W + (1/3) Z`. -/
theorem bm_avg3 : ∀ X Y Z : Set V, IsCompact X → IsCompact Y → IsCompact Z → X.Nonempty →
    Y.Nonempty → Z.Nonempty → min (volume X) (min (volume Y) (volume Z)) ≤
      volume (avg3 X Y Z) := by
  intro X Y Z hX hY hZ hX0 hY0 hZ0
  set W := (fun p : V × V => (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2) '' (X ×ˢ Y)
  have hW : IsCompact W := (hX.prod hY).image (by fun_prop)
  have hW0 : W.Nonempty := (hX0.prod hY0).image _
  have s1 : min (volume X) (volume Y) ≤ volume W :=
    bm_min hX hY hW hX0 hY0 (t := 1 / 2) ⟨by norm_num, by norm_num⟩ fun x hx y hy =>
      ⟨(x, y), ⟨hx, hy⟩, by simp only; norm_num⟩
  have s2 : min (volume W) (volume Z) ≤ volume (avg3 X Y Z) :=
    bm_min hW hZ (isCompact_avg3 hX hY hZ) hW0 hZ0 (t := 1 / 3) ⟨by norm_num, by norm_num⟩
      (by
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ z hz
        refine ⟨(x, y, z), ⟨hx, hy, hz⟩, ?_⟩
        simp only; module)
  rw [← min_assoc]
  exact (min_le_min s1 le_rfl).trans s2

/-- **Corollary 99(d)** with the Brunn–Minkowski inequality proved: `SymmCor.partD` without
`hBM`. Hypothesis `hJB` (John's ellipsoid with Ball's theorem, constant `u`) remains; see
`partD_H` for the form with the named hypothesis `H_ball91`. -/
theorem partD {K : Set V} (hK : IsCompact K) (hconv : Convex ℝ K) (A : V ≃ᵃ[ℝ] V)
    (hm : (⇑A)^[3] = id) (h1 : ∀ v, A.linear v = v → v = 0) (hAK : A '' K = K) {u : ℝ}
    (hJB : ∃ (e : V) (T : V →ₗ[ℝ] V), LinearMap.det T ≠ 0 ∧ ell e T ⊆ K ∧
      (volume K).toReal ≤ u * (volume (ell e T)).toReal) :
    (∀ j : ℕ, j ≠ 0 → CompletelyMixable (3 * j) (unifSet K)) ∧
    (∀ n : ℕ, n % 3 = 2 → 2 * u ≤ n → CompletelyMixable n (unifSet K)) ∧
    (∀ n : ℕ, n % 3 = 1 → 4 * u ≤ n → CompletelyMixable n (unifSet K)) :=
  SymmCor.partD hK hconv A hm h1 hAK hJB bm_avg3

end BM


/-! ### Task 2: the ellipsoid of maximal volume exists -/

section MaxEllipsoid

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- `ell e T` is an ellipsoid of maximal volume in `K`: it lies in `K`, and every ellipsoid
`e' + T'(B)` in `K` (possibly degenerate) has at most its volume. -/
def IsMaxEllipsoid (K : Set V) (e : V) (T : V →ₗ[ℝ] V) : Prop :=
  ell e T ⊆ K ∧ ∀ (e' : V) (T' : V →ₗ[ℝ] V), ell e' T' ⊆ K → volume (ell e' T') ≤ volume (ell e T)

/-- The admissible pairs `(e, T)`, `e + T(B) ⊆ K`, with `T` a continuous linear map. -/
def admissible (K : Set V) : Set (V × (V →L[ℝ] V)) :=
  {p | ∀ x ∈ closedBall (0 : V) 1, p.2 x + p.1 ∈ K}

lemma isClosed_admissible {K : Set V} (hK : IsClosed K) : IsClosed (admissible K) := by
  have : admissible K = ⋂ x ∈ closedBall (0 : V) 1,
      (fun p : V × (V →L[ℝ] V) => p.2 x + p.1) ⁻¹' K := by
    ext p; simp [admissible]
  rw [this]
  exact isClosed_biInter fun x _ => hK.preimage (by fun_prop)

lemma isCompact_admissible {K : Set V} (hK : IsCompact K) : IsCompact (admissible K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hR0 : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy => by simpa using hR hy
  refine (isCompact_closedBall (0 : V) R |>.prod (isCompact_closedBall
    (0 : V →L[ℝ] V) (R + R))).of_isClosed_subset (isClosed_admissible hK.isClosed) ?_
  rintro ⟨e, T⟩ hp
  have he : ‖e‖ ≤ R := hR0 _ (by simpa using hp 0 (by simp))
  have hRn : 0 ≤ R := (norm_nonneg e).trans he
  refine ⟨by simpa using he, ?_⟩
  simp only [mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun x hx => ?_
  have h1 := hR0 _ (hp x (by simp [hx]))
  calc ‖T x‖ = ‖(T x + e) - e‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖T x + e‖ + ‖e‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add h1 he

lemma volume_ell_le {e e' : V} {T T' : V →ₗ[ℝ] V}
    (h : |LinearMap.det T'| ≤ |LinearMap.det T|) : volume (ell e' T') ≤ volume (ell e T) := by
  rw [volume_ell, volume_ell]
  gcongr

/-- **Existence of an ellipsoid of maximal volume** (the first part of John's theorem). A compact
set `K` with nonempty interior contains an ellipsoid `e + T(B)` of maximal volume among all the
ellipsoids `e' + T'(B) ⊆ K`, and `det T ≠ 0`. Proof: the admissible pairs `(e, T)` form a
compact set, nonempty because `K` contains a ball, on which `|det T|` is continuous. -/
theorem exists_maxEllipsoid {K : Set V} (hK : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ (e : V) (T : V →ₗ[ℝ] V), LinearMap.det T ≠ 0 ∧ IsMaxEllipsoid K e T := by
  obtain ⟨p, hp⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  set ρ := r / 2
  have hρ : 0 < ρ := by positivity
  set T₀ : V →L[ℝ] V := ρ • ContinuousLinearMap.id ℝ V
  have hT₀ : (p, T₀) ∈ admissible K := by
    intro x hx
    apply interior_subset
    apply hball
    simp only [mem_ball, dist_eq_norm, T₀, smul_apply,
      ContinuousLinearMap.id_apply, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hρ.le]
    have : ‖x‖ ≤ 1 := by simpa using hx
    have hρr : ρ = r / 2 := rfl
    nlinarith [norm_nonneg x]
  have hcont : Continuous fun q : V × (V →L[ℝ] V) =>
      |LinearMap.det (q.2 : V →ₗ[ℝ] V)| :=
    (ContinuousLinearMap.continuous_det.comp continuous_snd).abs
  obtain ⟨⟨e, T⟩, hmem, hmax⟩ :=
    (isCompact_admissible hK).exists_isMaxOn ⟨_, hT₀⟩ hcont.continuousOn
  have hsub : ∀ (e' : V) (T' : V →ₗ[ℝ] V), ell e' T' ⊆ K →
      (e', LinearMap.toContinuousLinearMap T') ∈ admissible K :=
    fun e' T' h x hx => h ⟨x, hx, rfl⟩
  have hle : ∀ (e' : V) (T' : V →ₗ[ℝ] V), ell e' T' ⊆ K →
      |LinearMap.det T'| ≤ |LinearMap.det (T : V →ₗ[ℝ] V)| := fun e' T' h => by
    have := hmax (hsub e' T' h)
    simpa using this
  have hEK : ell e (T : V →ₗ[ℝ] V) ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩; exact hmem x hx
  refine ⟨e, T, ?_, hEK, fun e' T' h => volume_ell_le (hle e' T' h)⟩
  intro h0
  have h1 := hle p (T₀ : V →ₗ[ℝ] V) (by rintro _ ⟨x, hx, rfl⟩; exact hT₀ x hx)
  rw [h0, abs_zero] at h1
  have h2 : LinearMap.det (T₀ : V →ₗ[ℝ] V) = ρ ^ finrank ℝ V := by
    simp [T₀, LinearMap.det_smul]
  rw [h2] at h1
  have : 0 < |ρ ^ finrank ℝ V| := abs_pos.2 (pow_ne_zero _ hρ.ne')
  linarith

/-- **A centred ellipsoid of maximal volume** (proof of Corollary 99(a), the averaging step):
if `K` is convex and symmetric about `c`, compact with nonempty interior, it contains an
ellipsoid of maximal volume with centre `c`, even if a given maximal one is not centred
there. -/
theorem exists_maxEllipsoid_centred {K : Set V} {c : V} (hK : IsCompact K)
    (hint : (interior K).Nonempty) (hconv : Convex ℝ K)
    (hKs : AffineEquiv.pointReflection ℝ c '' K = K) :
    ∃ T : V →ₗ[ℝ] V, LinearMap.det T ≠ 0 ∧ IsMaxEllipsoid K c T := by
  obtain ⟨e, T, hT, hEK, hmax⟩ := exists_maxEllipsoid hK hint
  have hvol : volume (ell c T) = volume (ell e T) := by rw [volume_ell, volume_ell]
  exact ⟨T, hT, ell_center_subset hconv hKs hEK, fun e' T' h => hvol ▸ hmax e' T' h⟩

end MaxEllipsoid

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- **Corollary 99(d) in the plane** with the Brunn–Minkowski inequality proved:
`SymmCor.partD_plane` without `hBM`. -/
theorem partD_plane {K : Set (E 2)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (A : (E 2) ≃ᵃ[ℝ] (E 2)) (hm : (⇑A)^[3] = id) (hA : ∃ x, A x ≠ x) (hAK : A '' K = K)
    (hJB : ∃ (e : E 2) (T : (E 2) →ₗ[ℝ] (E 2)), LinearMap.det T ≠ 0 ∧ ell e T ⊆ K ∧
      (volume K).toReal ≤ 3 * √3 / Real.pi * (volume (ell e T)).toReal) :
    ∀ n : ℕ, 3 ≤ n → n ≠ 4 → CompletelyMixable n (unifSet K) :=
  SymmCor.partD_plane hK hconv A hm hA hAK hJB bm_avg3

/-! ### Task 3: Ball's volume-ratio theorems as named hypotheses, and Corollary 99(a), (d) -/

section Named

/-- A convex body: a compact convex set with nonempty interior. -/
def IsConvexBody {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set V) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- `|B^d|`, the volume of the closed unit ball of `ℝ^d`. -/
def ballVol (d : ℕ) : ℝ := (volume (closedBall (0 : E d) 1)).toReal

/-- `u_d = d^{d/2} (d+1)^{(d+1)/2} / (d! |B^d|)`, the ratio of the volume of the regular
simplex of `ℝ^d` to that of its inscribed ball, which is its ellipsoid of maximal volume. -/
def uBall (d : ℕ) : ℝ :=
  (d : ℝ) ^ ((d : ℝ) / 2) * ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / 2) / (d.factorial * ballVol d)

/-- **Ball's volume-ratio theorem for symmetric bodies** (K. Ball, *Volume ratios and a reverse
isoperimetric inequality*, J. London Math. Soc. 1991), in the form used by Corollary 99(a):
among centrally symmetric convex bodies of `ℝ^d` the cube has the largest ratio of its volume to
that of its ellipsoid of maximal volume, and that ratio is `2^d/|B^d|` (the ellipsoid of maximal
volume of `[-1,1]^d` is `B^d`). Explicitly: if `K ⊂ ℝ^d` is a convex body symmetric about
`c` and `E = e + T(B)` is an ellipsoid of maximal volume in `K`, then
`|K| ≤ (2^d/|B^d|) |E|`. -/
def H_ball91_symm (d : ℕ) : Prop :=
  ∀ (K : Set (E d)) (c : E d), IsConvexBody K → AffineEquiv.pointReflection ℝ c '' K = K →
    ∀ (e : E d) (T : (E d) →ₗ[ℝ] (E d)), IsMaxEllipsoid K e T →
      (volume K).toReal ≤ 2 ^ d / (volume (closedBall (0 : E d) 1)).toReal *
        (volume (ell e T)).toReal

/-- **Ball's volume-ratio theorem** (K. Ball, *Volume ratios and a reverse isoperimetric
inequality*, J. London Math. Soc. 1991), in the form used by Corollary 99(d): among all convex
bodies of `ℝ^d` the simplex has the largest ratio of its volume to that of its ellipsoid of
maximal volume, and for the regular simplex that ratio is `u_d` (`uBall d`). Explicitly: if
`K ⊂ ℝ^d` is a convex body and `E = e + T(B)` is an ellipsoid of maximal volume in `K`, then
`|K| ≤ u_d |E|`. -/
def H_ball91 (d : ℕ) : Prop :=
  ∀ K : Set (E d), IsConvexBody K → ∀ (e : E d) (T : (E d) →ₗ[ℝ] (E d)), IsMaxEllipsoid K e T →
    (volume K).toReal ≤ uBall d * (volume (ell e T)).toReal

variable {d : ℕ}

/-- The hypothesis `hJB` of `SymmCor.partA` from `H_ball91_symm` and the existence of an
ellipsoid of maximal volume. -/
theorem hJB_symm (hH : H_ball91_symm d) {K : Set (E d)} {c : E d} (hK : IsConvexBody K)
    (hKs : AffineEquiv.pointReflection ℝ c '' K = K) :
    ∃ (e : E d) (T : (E d) →ₗ[ℝ] (E d)), LinearMap.det T ≠ 0 ∧ ell e T ⊆ K ∧
      (volume K).toReal ≤ 2 ^ d / (volume (closedBall (0 : E d) 1)).toReal *
        (volume (ell e T)).toReal := by
  obtain ⟨e, T, hT, hmax⟩ := exists_maxEllipsoid hK.1 hK.2.2
  exact ⟨e, T, hT, hmax.1, hH K c hK hKs e T hmax⟩

/-- The hypothesis `hJB` of `SymmCor.partD` (with `u = u_d`) from `H_ball91` and the
existence of an ellipsoid of maximal volume. -/
theorem hJB_gen (hH : H_ball91 d) {K : Set (E d)} (hK : IsConvexBody K) :
    ∃ (e : E d) (T : (E d) →ₗ[ℝ] (E d)), LinearMap.det T ≠ 0 ∧ ell e T ⊆ K ∧
      (volume K).toReal ≤ uBall d * (volume (ell e T)).toReal := by
  obtain ⟨e, T, hT, hmax⟩ := exists_maxEllipsoid hK.1 hK.2.2
  exact ⟨e, T, hT, hmax.1, hH K hK e T hmax⟩

/-- **Corollary 99(a)** under the named hypothesis `H_ball91_symm d` (Ball's theorem); John's
ellipsoid (`exists_maxEllipsoid`) and Theorem 51 (`Ball.ball_completelyMixable`) are proved.
For a convex body `K ⊂ ℝ^d` symmetric about `c`, `U(K)` is `n`-completely mixable for every
even `n ≥ 2` and every odd `n ≥ 3·2^d/|B^d|`. -/
theorem partA_H (hH : H_ball91_symm d) {K : Set (E d)} {c : E d} (hK : IsConvexBody K)
    (hKs : AffineEquiv.pointReflection ℝ c '' K = K) :
    (∀ n : ℕ, Even n → n ≠ 0 → CompletelyMixable n (unifSet K)) ∧
      (∀ n : ℕ, Odd n → 3 * 2 ^ d / (volume (closedBall (0 : E d) 1)).toReal ≤ n →
        CompletelyMixable n (unifSet K)) :=
  Bridges.partA hK.1.isClosed.measurableSet (hK.1.measure_lt_top (μ := volume)).ne hK.2.1 hKs
    (hJB_symm hH hK hKs)

/-- **Corollary 99(a) in the plane** under `H_ball91_symm 2`: every `n ≥ 2` other than `3`. -/
theorem partA_plane_H (hH : H_ball91_symm 2) {K : Set (E 2)} {c : E 2} (hK : IsConvexBody K)
    (hKs : AffineEquiv.pointReflection ℝ c '' K = K) :
    ∀ n : ℕ, 2 ≤ n → n ≠ 3 → CompletelyMixable n (unifSet K) :=
  BallBridge.partA_plane hK.1.isClosed.measurableSet (hK.1.measure_lt_top (μ := volume)).ne
    hK.2.1 hKs (hJB_symm hH hK hKs)

/-- **Corollary 99(a) in `ℝ³`** under `H_ball91_symm 3`: every `n ≥ 2` other than `3` and
`5`. -/
theorem partA_space_H (hH : H_ball91_symm 3) {K : Set (E 3)} {c : E 3} (hK : IsConvexBody K)
    (hKs : AffineEquiv.pointReflection ℝ c '' K = K) :
    ∀ n : ℕ, 2 ≤ n → n ≠ 3 → n ≠ 5 → CompletelyMixable n (unifSet K) :=
  BallBridge.partA_space hK.1.isClosed.measurableSet (hK.1.measure_lt_top (μ := volume)).ne
    hK.2.1 hKs (hJB_symm hH hK hKs)

/-- **Corollary 99(d)** under the named hypothesis `H_ball91 d`; John's ellipsoid and the
Brunn–Minkowski inequality are proved. For a convex body `K ⊂ ℝ^d` with an affine bijection
`A`, `A³ = id`, `A(K) = K`, whose linear part has no eigenvalue `1`, `U(K)` is
`n`-completely mixable for every positive multiple `n` of `3`, every `n ≡ 2 (mod 3)` with
`n ≥ 2u_d` and every `n ≡ 1 (mod 3)` with `n ≥ 4u_d`. -/
theorem partD_H (hH : H_ball91 d) {K : Set (E d)} (hK : IsConvexBody K) (A : (E d) ≃ᵃ[ℝ] (E d))
    (hm : (⇑A)^[3] = id) (h1 : ∀ v, A.linear v = v → v = 0) (hAK : A '' K = K) :
    (∀ j : ℕ, j ≠ 0 → CompletelyMixable (3 * j) (unifSet K)) ∧
    (∀ n : ℕ, n % 3 = 2 → 2 * uBall d ≤ n → CompletelyMixable n (unifSet K)) ∧
    (∀ n : ℕ, n % 3 = 1 → 4 * uBall d ≤ n → CompletelyMixable n (unifSet K)) :=
  partD hK.1 hK.2.1 A hm h1 hAK (hJB_gen hH hK)

lemma ballVol_two : ballVol 2 = Real.pi := volume_closedBall_two

/-- `u₂ = 3√3/π`. -/
lemma uBall_two : uBall 2 = 3 * √3 / Real.pi := by
  rw [← u_two, uBall, ballVol_two]
  norm_num

/-- **Corollary 99(d) in the plane** under `H_ball91 2`: for a planar convex body with an affine
symmetry `A ≠ id` of order `3`, `U(K)` is `n`-completely mixable for every `n ≥ 3` other
than `4`. -/
theorem partD_plane_H (hH : H_ball91 2) {K : Set (E 2)} (hK : IsConvexBody K)
    (A : (E 2) ≃ᵃ[ℝ] (E 2)) (hm : (⇑A)^[3] = id) (hA : ∃ x, A x ≠ x) (hAK : A '' K = K) :
    ∀ n : ℕ, 3 ≤ n → n ≠ 4 → CompletelyMixable n (unifSet K) :=
  partD_plane hK.1 hK.2.1 A hm hA hAK (uBall_two ▸ hJB_gen hH hK)

end Named

/-! ### Task 4: Corollary 99(c) for the simplex, the cube and the cross-polytope -/

section Families

/-- The constant `ballC m` of `SymmCor.partB` is `|B^m|` (`m ≥ 1`). -/
lemma ballC_eq_ballVol {m : ℕ} (hm : 0 < m) : ballC m = ballVol m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hG : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [ballVol, EuclideanSpace.volume_closedBall, ballC, two_gamma_three_halves,
    ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin,
    ENNReal.toReal_ofReal (div_nonneg (by positivity) hG.le)]

/-- `v_m = 2^m m^{m/2}/(m! |B^m|)`, the constant of Corollary 99(b), is `vcross m`
(`m ≥ 1`). -/
lemma vcross_eq {m : ℕ} (hm : 0 < m) :
    vcross m = 2 ^ m * √m ^ m / (m.factorial * ballVol m) := by
  rw [vcross, ballC_eq_ballVol hm]

lemma haar_W (m : ℕ) : (volume : Measure ((Fin m → ℝ) × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- **Corollary 99(c), the three infinite families**, in `ℝ^d`, `d ≥ 3`, for every affine image
of the model bodies (so in particular for the regular ones):
* a simplex `conv{p₀, …, p_d}` (`p` affinely independent) is `n`-completely mixable, `n ≥ 1`,
  exactly when `n ≥ d + 1` (Corollary 45, `Theorem27.simplex_completelyMixable_iff'`);
* every affine image of the cube `[0,1]^d` is `n`-completely mixable for every `n ≥ 2`
  (Lemma 1 and the scaling property of the cube, `ConeMix.scalingProperty_cube`);
* every affine image of the cross-polytope `{(y, z) : ∑ |y_i| + |z| ≤ 1}` of
  `ℝ^{d-1} × ℝ` is `n`-completely mixable for every even `n ≥ 2` and every odd
  `n ≥ 3 v_{d-1}` (Corollary 99(b), `Bipyr.cor99b`).
With the classification of the regular polytopes (Schläfli; not formalised) this gives the last
sentence of Corollary 99(c). -/
theorem cor99c_families {d : ℕ} (hd : 3 ≤ d) :
    (∀ p : Fin (d + 1) → E d, AffineIndependent ℝ p → ∀ n : ℕ, 1 ≤ n →
      (CompletelyMixable n (unifSet (convexHull ℝ (range p))) ↔ d + 1 ≤ n)) ∧
    (∀ (A : (Fin d → ℝ) ≃L[ℝ] E d) (b : E d) (n : ℕ), 2 ≤ n →
      CompletelyMixable n (unifSet ((fun x => A x + b) '' FrustumMix.cubeSet d))) ∧
    (∀ (A : W (d - 1) ≃L[ℝ] E d) (b : E d),
      (∀ n : ℕ, Even n → n ≠ 0 →
        CompletelyMixable n (unifSet ((fun x => A x + b) '' crossPoly (d - 1)))) ∧
      (∀ n : ℕ, Odd n → 3 * vcross (d - 1) ≤ n →
        CompletelyMixable n (unifSet ((fun x => A x + b) '' crossPoly (d - 1))))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨fun p hp n hn => ?_, fun A b n hn => ?_, fun A b => ?_⟩
  · exact Theorem27.simplex_completelyMixable_iff' (m := m) hp finrank_euclideanSpace_fin hn
  · rw [Combined.completelyMixable_unifSet_image_iff]
    exact ScaledB.completelyMixable_of_scalingProperty (ConeMix.scalingProperty_cube _) hn
      (by exact_mod_cast hn)
  · have := haar_W m
    simp only [Nat.add_sub_cancel]
    obtain ⟨h1, h2⟩ := Bipyr.cor99b (m := m) (by omega)
    refine ⟨fun n hn hn0 => ?_, fun n hn hle => ?_⟩
    · rw [Combined.completelyMixable_unifSet_image_iff]; exact h1 n hn hn0
    · rw [Combined.completelyMixable_unifSet_image_iff]; exact h2 n hn hle

/-- **Corollary 99(c), the cross-polytopes of `ℝ³`, `ℝ⁴`, `ℝ⁵`**, for every affine image of the
model cross-polytope: the octahedron is `n`-completely mixable for every `n ≥ 2` (Theorem 70,
`Bipyr.octahedron`), the cross-polytope of `ℝ⁴` for every `n ≥ 2` other than `3`, and that of
`ℝ⁵` for every `n ≥ 2` other than `3` and `5` (Corollary 99(b)). So each of them is
`n`-completely mixable for every `n ≥ d + 1`. -/
theorem cor99c_cross_low :
    (∀ (A : W 2 ≃L[ℝ] E 3) (b : E 3) (n : ℕ), 2 ≤ n →
      CompletelyMixable n (unifSet ((fun x => A x + b) '' crossPoly 2))) ∧
    (∀ (A : W 3 ≃L[ℝ] E 4) (b : E 4) (n : ℕ), 2 ≤ n → n ≠ 3 →
      CompletelyMixable n (unifSet ((fun x => A x + b) '' crossPoly 3))) ∧
    (∀ (A : W 4 ≃L[ℝ] E 5) (b : E 5) (n : ℕ), 2 ≤ n → n ≠ 3 → n ≠ 5 →
      CompletelyMixable n (unifSet ((fun x => A x + b) '' crossPoly 4))) := by
  have := haar_W 2
  have := haar_W 3
  have := haar_W 4
  refine ⟨fun A b n hn => ?_, fun A b n hn h3 => ?_, fun A b n hn h3 h5 => ?_⟩
  · rw [Combined.completelyMixable_unifSet_image_iff]; exact Bipyr.octahedron hn
  · rw [Combined.completelyMixable_unifSet_image_iff]; exact Bipyr.cor99b_four n hn h3
  · rw [Combined.completelyMixable_unifSet_image_iff]; exact Bipyr.cor99b_five n hn h3 h5

end Families

/-! ### Task 5: Remark 100 -/

section Remark100

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

/-- **Remark 100, a core of at least `3/5` of the volume**, in any dimension: if `K` and
`L ⊆ K` are symmetric about `c`, `0 < |K| < ∞`, `U(L)` is `3`-completely mixable and
`|L| ≥ (3/5)|K|`, then `U(K)` is `n`-completely mixable for every `n ≥ 4`. -/
theorem core_three_fifths_gen {K L : Set V} {c : V} (hK : MeasurableSet K) (hKfin : volume K ≠ ∞)
    (hK0 : volume K ≠ 0) (hL : MeasurableSet L) (hLK : L ⊆ K)
    (hKs : AffineEquiv.pointReflection ℝ c '' K = K)
    (hLs : AffineEquiv.pointReflection ℝ c '' L = L) (h3 : CompletelyMixable 3 (unifSet L))
    (hvol : 3 / 5 * (volume K).toReal ≤ (volume L).toReal) :
    ∀ n : ℕ, 4 ≤ n → CompletelyMixable n (unifSet K) := by
  have hκ : 0 < (volume K).toReal := ENNReal.toReal_pos hK0 hKfin
  have hL0 : volume L ≠ 0 := fun h => by
    rw [h, ENNReal.toReal_zero] at hvol; linarith
  obtain ⟨hev, hodd⟩ := completelyMixable_centralSymm hK hL hLK hKs hLs hL0 hKfin h3
  intro n hn
  rcases Nat.even_or_odd n with he | ho
  · exact hev n he (by omega)
  · refine hodd n ho ?_
    have h5 : (5 : ℝ) ≤ n := by
      obtain ⟨k, rfl⟩ := ho
      exact_mod_cast (show 5 ≤ 2 * k + 1 by omega)
    have := ENNReal.toReal_nonneg (a := volume L)
    nlinarith

/-- **Remark 100, a core of at least `3/5` of the volume, in `ℝ³`**: a convex body `K ⊂ ℝ³`
symmetric about `c` that contains a measurable set `L` symmetric about `c`, with `U(L)`
`3`-completely mixable and `|L| ≥ (3/5)|K|`, has `U(K)` `n`-completely mixable for every
`n ≥ 4`. -/
theorem core_three_fifths {K L : Set (E 3)} {c : E 3} (hK : IsConvexBody K)
    (hKs : AffineEquiv.pointReflection ℝ c '' K = K) (hL : MeasurableSet L) (hLK : L ⊆ K)
    (hLs : AffineEquiv.pointReflection ℝ c '' L = L) (h3 : CompletelyMixable 3 (unifSet L))
    (hvol : 3 / 5 * (volume K).toReal ≤ (volume L).toReal) :
    ∀ n : ℕ, 4 ≤ n → CompletelyMixable n (unifSet K) :=
  core_three_fifths_gen hK.1.isClosed.measurableSet (hK.1.measure_lt_top (μ := volume)).ne
    (Measure.measure_pos_of_nonempty_interior _ hK.2.2).ne' hL hLK hKs hLs h3 hvol

/-- **Remark 100**: the construction of Proposition 98 with `j ≥ 1` orbits of length `m` and a
core of `r ≥ 2` points needs `n = j m + r ≥ m + 2`. -/
theorem orbit_bound {j m r : ℕ} (hj : 1 ≤ j) (hr : 2 ≤ r) : m + 2 ≤ j * m + r := by
  nlinarith

/-- **Remark 100**: for `m ≥ 2` and `n < m + 2`, `n ≠ m`, `n` is neither `j m` (orbits alone,
`j ≥ 1`) nor `j m + r` (orbits with a core, `j ≥ 1`, `r ≥ 2`); for central symmetry (`m = 2`)
this is `n = 3`, for a symmetry of order `3` it is `n = 4`. -/
theorem no_orbit_construction {m n : ℕ} (hm : 2 ≤ m) (hn : n < m + 2) (hnm : n ≠ m) :
    ¬ (∃ j, 1 ≤ j ∧ n = j * m) ∧ ¬ (∃ j r, 1 ≤ j ∧ 2 ≤ r ∧ n = j * m + r) := by
  refine ⟨fun ⟨j, hj, h⟩ => ?_, fun ⟨j, r, hj, hr, h⟩ => ?_⟩
  · rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · obtain rfl : j = 1 := by omega
      exact hnm (by simpa using h)
    · nlinarith
  · have := orbit_bound (m := m) hj hr
    omega

/-- **Remark 100, `j = 0`**: the construction without orbits, `n = r`, has the condition
`r |K| ≤ n |L|` only when `|L| = |K|`, that is `L = K` up to a null set and `U(L) = U(K)`. In
Proposition 98 with central symmetry this is the case `n = 3`. -/
theorem core_forces_full {K L : Set V} (hL : MeasurableSet L) (hLK : L ⊆ K)
    (hKfin : volume K ≠ ∞) {m r : ℕ} (hr : r ≠ 0)
    (hcond : (r : ℝ) * (volume K).toReal ≤ ((0 * m + r : ℕ) : ℝ) * (volume L).toReal) :
    volume L = volume K ∧ unifSet L = unifSet K := by
  have hLfin : volume L ≠ ∞ := ne_top_of_le_ne_top hKfin (measure_mono hLK)
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [zero_mul, zero_add] at hcond
  have h1 : (volume K).toReal ≤ (volume L).toReal := le_of_mul_le_mul_left hcond hr'
  have h2 : volume K ≤ volume L := (ENNReal.toReal_le_toReal hKfin hLfin).1 h1
  exact ⟨le_antisymm (measure_mono hLK) h2, unifSet_eq_of_volume_le hL hLK hKfin h2⟩

end Remark100

end Mixes.SymmNamed
