import Mixes.PolyB
import Mixes.Combined

/-!
# Odd regular polygons as sliced bodies (Corollary 80 (b), Remark 81, Corollary 96 (d))

The regular `k`-gon `PolyB.poly k` (inradius `1`, centre `0`), `k` odd, sliced perpendicular to
the real axis from the side `Re z = 1` (level `0`) to the opposite vertex `-sec(π/k)` (level `1`).

* `rprof k`: the half-width at the level `s`, the minimum over the sides `j = 1, …, (k-1)/2`
  (normals with positive imaginary part) of the affine bounds `gs k j`; concave by construction.
* `body k`: the body `ScaledB.bodyL` of Corollary 80 (b) for this profile, `c ≡ 0`.
* `poly_eq_image`: an affine bijection `axisEquiv` maps `body k` onto `poly k`.
* `rprof_zero` (`r(0) = tan(π/k)`), `rprof_one` (`r(1) = 0`), `rprof_le_vertex` and
  `rprof_vertex` (`max r = sec(π/k) sin(3π/k)` for `k = 5, 7`).
* `sbar_eq`: the mean level is `cos(π/k)/(1 + cos(π/k))`, from the centroid of `poly k`.
* `cor80b_odd`, `pentagon_ge_six`, `pentagon_ge_five`, `heptagon_ratio_lt`, `heptagon_ge_nine`.
-/

open MeasureTheory Set Real

noncomputable section

namespace Mixes.PolySlice

open PolyB

/-- The circumradius `sec(π/k)` of `poly k`. -/
def circ (k : ℕ) : ℝ := 1 / cos (π / k)

/-- The length of the axis: inradius plus circumradius. -/
def hgt (k : ℕ) : ℝ := 1 + circ k

/-- The angle `2πj/k` of the `j`-th side normal. -/
def th (k j : ℕ) : ℝ := 2 * π * j / k

/-- The real part of the points at the level `s`. -/
def xs (k : ℕ) (s : ℝ) : ℝ := 1 - hgt k * s

/-- The bound on `|Im z|` from the sides `j` and `k - j` at the real part `x`. -/
def gs (k j : ℕ) (x : ℝ) : ℝ := (1 - x * cos (th k j)) / sin (th k j)

/-- The sides with normals of positive imaginary part, `j = 1, …, ⌊k/2⌋`. -/
def idx (k : ℕ) : Finset ℕ := Finset.Icc 1 (k / 2)

/-- The profile: the half-width of the slice at the level `s`. -/
def rprof (k : ℕ) (s : ℝ) : ℝ :=
  if h : (idx k).Nonempty then (idx k).inf' h (fun j => gs k j (xs k s)) else 0

variable {k : ℕ}

lemma idx_ne (hk : 3 ≤ k) : (idx k).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩

lemma rprof_eq (hk : 3 ≤ k) (s : ℝ) :
    rprof k s = (idx k).inf' (idx_ne hk) (fun j => gs k j (xs k s)) := by
  simp [rprof, idx_ne hk]

lemma mem_idx {j : ℕ} : j ∈ idx k ↔ 1 ≤ j ∧ j ≤ k / 2 := Finset.mem_Icc

lemma kpos (hk : 3 ≤ k) : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)

lemma cos_pik_pos (hk : 3 ≤ k) : 0 < cos (π / k) := by
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  apply cos_pos_of_mem_Ioo
  constructor
  · have := pi_pos; have := kpos hk; linarith [div_pos pi_pos (kpos hk)]
  · rw [div_lt_iff₀ (kpos hk)]; nlinarith [pi_pos]

lemma circ_mul (hk : 3 ≤ k) : circ k * cos (π / k) = 1 := by
  rw [circ]; field_simp [(cos_pik_pos hk).ne']

lemma circ_pos (hk : 3 ≤ k) : 0 < circ k := by
  rw [circ]; exact div_pos one_pos (cos_pik_pos hk)

lemma hgt_pos (hk : 3 ≤ k) : 0 < hgt k := by rw [hgt]; linarith [circ_pos hk]

/-- `2 ⌊k/2⌋ + 1 = k` for odd `k`, in `ℝ`. -/
lemma two_half (ho : Odd k) : 2 * ((k / 2 : ℕ) : ℝ) + 1 = k := by
  have h : 2 * (k / 2) + 1 = k := by rcases ho with ⟨m, rfl⟩; omega
  exact_mod_cast h

lemma th_pos {j : ℕ} (hk : 3 ≤ k) (hj : j ∈ idx k) : 0 < th k j := by
  have : (1:ℝ) ≤ j := by exact_mod_cast (mem_idx.1 hj).1
  have := kpos hk; have := pi_pos
  rw [th]; positivity

/-- The angles of the sides in `idx k` are at most `π - π/k`. -/
lemma th_le {j : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hj : j ∈ idx k) : th k j ≤ π - π / k := by
  have hj2 : (j:ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (mem_idx.1 hj).2
  have h2 := two_half ho
  have hk0 := kpos hk
  rw [th, div_le_iff₀ hk0, sub_mul, div_mul_cancel₀ _ hk0.ne']
  nlinarith [pi_pos]

lemma pik_pos (hk : 3 ≤ k) : 0 < π / k := div_pos pi_pos (kpos hk)

lemma pik_lt (hk : 3 ≤ k) : π / k < π := by
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_lt_iff₀ (kpos hk)]; nlinarith [pi_pos]

lemma th_lt_pi {j : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hj : j ∈ idx k) : th k j < π := by
  linarith [th_le hk ho hj, pik_pos hk]

lemma sin_th_pos {j : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hj : j ∈ idx k) : 0 < sin (th k j) :=
  sin_pos_of_pos_of_lt_pi (th_pos hk hj) (th_lt_pi hk ho hj)

lemma th_half (ho : Odd k) (hk : 3 ≤ k) : th k (k / 2) = π - π / k := by
  have h2 := two_half ho
  have hk0 := kpos hk
  rw [th]; field_simp; linarith

lemma half_mem (hk : 3 ≤ k) : k / 2 ∈ idx k := mem_idx.2 ⟨by omega, le_rfl⟩

lemma re_conj_nrm (z : ℂ) (k j : ℕ) :
    (z * (starRingEnd ℂ) (nrm k j)).re = z.re * cos (th k j) + z.im * sin (th k j) := by
  rw [nrm_eq_ee, re_mul_conj_ee]; simp [th]

lemma th_sub {j : ℕ} (hk : 3 ≤ k) (hj : j ≤ k) : th k (k - j) = 2 * π - th k j := by
  have hk0 := kpos hk
  rw [th, th, Nat.cast_sub hj]; field_simp

/-- **The polygon by its half-widths**: for odd `k ≥ 3`, `z ∈ poly k` iff `Re z ≤ 1` and
`|Im z| ≤ gs k j (Re z)` for every side `j = 1, …, (k-1)/2`. -/
theorem mem_poly_iff_gs (hk : 3 ≤ k) (ho : Odd k) (z : ℂ) :
    z ∈ poly k ↔ z.re ≤ 1 ∧ ∀ j ∈ idx k, |z.im| ≤ gs k j z.re := by
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · have := h 0 (by omega)
      rw [re_conj_nrm] at this
      simpa [th] using this
    · have hj' := mem_idx.1 hj
      have h1 := h j (by omega)
      have h2 := h (k - j) (by omega)
      rw [re_conj_nrm] at h1 h2
      rw [th_sub hk (by omega), cos_two_pi_sub, sin_two_pi_sub] at h2
      have hs := sin_th_pos hk ho hj
      rw [gs, le_div_iff₀ hs]
      rcases abs_cases z.im with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> linarith
  · rintro ⟨h0, h⟩ j hj
    rw [re_conj_nrm]
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simpa [th] using h0
    rcases le_or_gt j (k / 2) with hle | hgt'
    · have hm : j ∈ idx k := mem_idx.2 ⟨hjp, hle⟩
      have hs := sin_th_pos hk ho hm
      have := h j hm
      rw [gs, le_div_iff₀ hs] at this
      nlinarith [le_abs_self z.im]
    · have hm : k - j ∈ idx k := mem_idx.2 ⟨by omega, by omega⟩
      have hs := sin_th_pos hk ho hm
      have := h (k - j) hm
      rw [gs, le_div_iff₀ hs] at this
      have e := th_sub hk (show k - j ≤ k by omega)
      rw [Nat.sub_sub_self (by omega : j ≤ k)] at e
      rw [e, cos_two_pi_sub, sin_two_pi_sub]
      nlinarith [neg_abs_le z.im]

lemma xs_inv (hk : 3 ≤ k) (x : ℝ) : xs k ((1 - x) / hgt k) = x := by
  rw [xs]; field_simp [(hgt_pos hk).ne']; ring

/-- `z ∈ poly k` iff `Re z ≤ 1` and `|Im z| ≤ r(s)` at the level
`s = (1 - Re z)/(1 + sec(π/k))`. -/
theorem mem_poly_iff_rprof (hk : 3 ≤ k) (ho : Odd k) (z : ℂ) :
    z ∈ poly k ↔ z.re ≤ 1 ∧ |z.im| ≤ rprof k ((1 - z.re) / hgt k) := by
  rw [mem_poly_iff_gs hk ho, rprof_eq hk, Finset.le_inf'_iff, xs_inv hk]

/-! ### The values of the profile -/

lemma xs_one : xs k 1 = - circ k := by rw [xs, hgt]; ring

lemma gs_half (hk : 3 ≤ k) (ho : Odd k) (x : ℝ) :
    gs k (k / 2) x = (1 + x * cos (π / k)) / sin (π / k) := by
  rw [gs, th_half ho hk, cos_pi_sub, sin_pi_sub]; ring

/-- `r(1) = 0`: the level `1` is the vertex `-sec(π/k)`. -/
theorem rprof_one (hk : 3 ≤ k) (ho : Odd k) : rprof k 1 = 0 := by
  rw [rprof_eq hk]
  apply le_antisymm
  · refine (Finset.inf'_le _ (half_mem hk)).trans (le_of_eq ?_)
    rw [gs_half hk ho, xs_one]
    have := circ_mul hk
    rw [show 1 + -circ k * cos (π / k) = 0 by linarith, zero_div]
  · refine Finset.le_inf' _ _ fun j hj => ?_
    rw [gs, xs_one]
    apply div_nonneg _ (sin_th_pos hk ho hj).le
    have hc : cos (π - π / k) ≤ cos (th k j) :=
      cos_le_cos_of_nonneg_of_le_pi (th_pos hk hj).le (by linarith [pik_pos hk])
        (th_le hk ho hj)
    rw [cos_pi_sub] at hc
    have := circ_mul hk
    have := circ_pos hk
    nlinarith

lemma sin_pik_pos (hk : 3 ≤ k) : 0 < sin (π / k) :=
  sin_pos_of_pos_of_lt_pi (pik_pos hk) (pik_lt hk)

/-- Beyond the vertex the profile is negative. -/
lemma rprof_neg (hk : 3 ≤ k) (ho : Odd k) {s : ℝ} (hs : 1 < s) : rprof k s < 0 := by
  rw [rprof_eq hk]
  refine lt_of_le_of_lt (Finset.inf'_le _ (half_mem hk)) ?_
  rw [gs_half hk ho, xs]
  apply div_neg_of_neg_of_pos _ (sin_pik_pos hk)
  have := circ_mul hk
  have hc := cos_pik_pos hk
  have hh := hgt_pos hk
  have h1 : 0 < (hgt k * s - hgt k) * cos (π / k) := mul_pos (by nlinarith) hc
  have h3 : hgt k * cos (π / k) = cos (π / k) + 1 := by rw [hgt, add_mul, circ_mul hk, one_mul]
  nlinarith

lemma half_angle {a : ℝ} (h1 : 0 < a) (h2 : a < π / 2) :
    (1 - cos (2 * a)) / sin (2 * a) = tan a := by
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos])
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  rw [cos_two_mul, sin_two_mul, tan_eq_sin_div_cos, cos_sq']
  field_simp
  ring

/-- `r(0) = tan(π/k)`: the level `0` is the side `Re z = 1`, of half-length `tan(π/k)`. -/
theorem rprof_zero (hk : 3 ≤ k) (ho : Odd k) : rprof k 0 = tan (π / k) := by
  have hk0 := kpos hk
  have hxs : xs k 0 = 1 := by simp [xs]
  have hlt : ∀ j ∈ idx k, π * j / k < π / 2 := by
    intro j hj
    have := th_lt_pi hk ho hj
    rw [th] at this
    have e : 2 * π * j / k = 2 * (π * j / k) := by ring
    linarith
  have key : ∀ j ∈ idx k, gs k j 1 = tan (π * j / k) := by
    intro j hj
    have h1 : 0 < π * j / k := by
      have : (1:ℝ) ≤ j := by exact_mod_cast (mem_idx.1 hj).1
      have := pi_pos; positivity
    rw [gs, one_mul, ← half_angle h1 (hlt j hj), th]; ring_nf
  have h1m : 1 ∈ idx k := mem_idx.2 ⟨le_rfl, by omega⟩
  rw [rprof_eq hk, hxs]
  apply le_antisymm
  · refine (Finset.inf'_le _ h1m).trans (le_of_eq ?_)
    rw [key 1 h1m]; simp
  · refine Finset.le_inf' _ _ fun j hj => ?_
    rw [key j hj]
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (mem_idx.1 hj).1
    rcases eq_or_lt_of_le hj1 with h | h
    · rw [← h]; simp
    · refine (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pik_pos hk, pi_pos]) (hlt j hj)
        ?_).le
      rw [div_lt_div_iff_of_pos_right hk0]; nlinarith [pi_pos]

/-! ### Concavity, continuity, sign -/

/-- The profile is concave (a minimum of affine functions). -/
theorem rprof_concave (hk : 3 ≤ k) : ConcaveOn ℝ univ (rprof k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, rprof_eq hk]
  refine Finset.le_inf' _ _ fun j hj => ?_
  have e : gs k j (xs k (a * x + b * y)) = a * gs k j (xs k x) + b * gs k j (xs k y) := by
    simp only [gs, xs]
    rw [show b = 1 - a by linarith]
    ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) ha)
    (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hb)

theorem rprof_continuous (hk : 3 ≤ k) : Continuous (rprof k) := by
  have : rprof k = fun s => (idx k).inf' (idx_ne hk) (fun j => gs k j (xs k s)) :=
    funext (rprof_eq hk)
  rw [this]
  exact Continuous.finset_inf'_apply (idx_ne hk) fun j _ => by
    simp only [gs, xs]; fun_prop

/-- On `[0, 1]` the profile lies above the chord `(1 - s) tan(π/k)`. -/
lemma rprof_ge_chord (hk : 3 ≤ k) (ho : Odd k) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (1 - s) * tan (π / k) ≤ rprof k s := by
  have h := (rprof_concave hk).2 (mem_univ 0) (mem_univ 1) (sub_nonneg.2 hs.2) hs.1
    (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, rprof_zero hk ho, rprof_one hk ho]
    at h
  linarith

lemma tan_pik_pos (hk : 3 ≤ k) : 0 < tan (π / k) := by
  rw [tan_eq_sin_div_cos]
  exact div_pos (sin_pik_pos hk) (cos_pik_pos hk)

lemma rprof_nonneg (hk : 3 ≤ k) (ho : Odd k) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ rprof k s :=
  le_trans (mul_nonneg (sub_nonneg.2 hs.2) (tan_pik_pos hk).le) (rprof_ge_chord hk ho hs)

lemma rprof_pos (hk : 3 ≤ k) (ho : Odd k) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < rprof k s :=
  lt_of_lt_of_le (mul_pos (sub_pos.2 hs.2) (tan_pik_pos hk))
    (rprof_ge_chord hk ho (Ioo_subset_Icc_self hs))

/-! ### The affine bijection onto the polygon -/

/-- The linear part of the affine bijection `(s, v) ↦ 1 - (1 + sec(π/k)) s + i v₀`. -/
def axisLin (k : ℕ) (hk : 3 ≤ k) : (ℝ × (Fin 1 → ℝ)) ≃ₗ[ℝ] ℂ where
  toFun p := ⟨-(hgt k * p.1), p.2 0⟩
  invFun z := (-z.re / hgt k, fun _ => z.im)
  map_add' p q := by apply Complex.ext <;> simp <;> ring
  map_smul' a p := by apply Complex.ext <;> simp <;> ring
  left_inv p := by
    have := (hgt_pos hk).ne'
    refine Prod.ext ?_ ?_
    · simp only; field_simp
    · funext i; rw [Subsingleton.elim i 0]
  right_inv z := by
    have := (hgt_pos hk).ne'
    apply Complex.ext <;> simp only <;> field_simp

/-- The linear part as a continuous linear equivalence. -/
def axisEquiv (k : ℕ) (hk : 3 ≤ k) : (ℝ × (Fin 1 → ℝ)) ≃L[ℝ] ℂ :=
  (axisLin k hk).toContinuousLinearEquiv

lemma axisEquiv_re (hk : 3 ≤ k) (p : ℝ × (Fin 1 → ℝ)) :
    (axisEquiv k hk p).re = -(hgt k * p.1) := rfl

lemma axisEquiv_im (hk : 3 ≤ k) (p : ℝ × (Fin 1 → ℝ)) :
    (axisEquiv k hk p).im = p.2 0 := rfl

/-- The sliced body of Corollary 80 (b) for the profile `rprof k` and the centre line `c ≡ 0`:
`{(s, r(s) y) : 0 ≤ s ≤ 1, -1 ≤ y ≤ 1}`. -/
def body (k : ℕ) : Set (ℝ × (Fin 1 → ℝ)) :=
  ScaledB.bodyL (ScaledB.diagMap (V := fun _ : Fin 1 => ℝ) fun _ => rprof k)
    (fun s => (0 : Fin 1 → ℝ) + s • (0 : Fin 1 → ℝ)) (univ.pi fun _ => Icc (-1:ℝ) 1)

/-- **The odd polygon as a sliced body**: for odd `k ≥ 3` the affine bijection
`(s, v) ↦ 1 - (1 + sec(π/k)) s + i v₀` maps `body k` onto `poly k`. -/
theorem poly_eq_image (hk : 3 ≤ k) (ho : Odd k) :
    poly k = (fun p => axisEquiv k hk p + 1) '' body k := by
  have hh := hgt_pos hk
  ext z
  constructor
  · intro hz
    rw [mem_poly_iff_rprof hk ho] at hz
    obtain ⟨h1, h2⟩ := hz
    set s := (1 - z.re) / hgt k with hsdef
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hh.le
    have hs1 : s ≤ 1 := by
      by_contra h
      linarith [rprof_neg hk ho (not_le.1 h), abs_nonneg z.im]
    set r := rprof k s with hr
    set y : Fin 1 → ℝ := fun _ => if r = 0 then 0 else z.im / r with hy
    refine ⟨ScaledB.secL (ScaledB.diagMap (V := fun _ : Fin 1 => ℝ) fun _ => rprof k)
      (fun s => (0 : Fin 1 → ℝ) + s • (0 : Fin 1 → ℝ)) (s, y),
      ⟨(s, y), ⟨⟨hs0, hs1⟩, ?_⟩, rfl⟩, ?_⟩
    · intro i _
      simp only [hy]
      split_ifs with h0
      · exact ⟨by norm_num, by norm_num⟩
      · have hrpos : 0 < r := lt_of_le_of_ne (le_trans (abs_nonneg _) h2) (Ne.symm h0)
        have := abs_le.1 ((abs_div z.im r).symm ▸ (abs_of_pos hrpos).symm ▸
          (div_le_one hrpos).2 h2)
        exact ⟨this.1, this.2⟩
    · apply Complex.ext
      · simp only [Complex.add_re, axisEquiv_re, ScaledB.secL, Complex.one_re, hsdef]
        field_simp
        ring
      · simp only [Complex.add_im, axisEquiv_im, ScaledB.secL, ScaledB.diagMap, Complex.one_im,
          hy, add_zero, smul_zero, zero_add, smul_eq_mul]
        split_ifs with h0
        · rw [h0] at h2
          have := abs_nonpos_iff.1 h2
          rw [this, mul_zero]
        · rw [← hr]; field_simp
  · rintro ⟨p, ⟨q, ⟨⟨hq0, hq1⟩, hqF⟩, rfl⟩, rfl⟩
    rw [mem_poly_iff_rprof hk ho]
    have hy := hqF 0 (mem_univ _)
    simp only [Complex.add_re, axisEquiv_re, ScaledB.secL, Complex.one_re, Complex.add_im,
      axisEquiv_im, ScaledB.diagMap, Complex.one_im, add_zero, smul_zero, zero_add, smul_eq_mul]
    have e : (1 - (-(hgt k * q.1) + 1)) / hgt k = q.1 := by
      rw [show 1 - (-(hgt k * q.1) + 1) = hgt k * q.1 by ring]; field_simp
    rw [e]
    refine ⟨by nlinarith, ?_⟩
    have hr0 := rprof_nonneg hk ho ⟨hq0, hq1⟩
    rw [abs_mul, abs_of_nonneg hr0]
    have : |q.2 0| ≤ 1 := abs_le.2 hy
    nlinarith

lemma haar_slice : (volume : Measure (ℝ × (Fin 1 → ℝ))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Complete mixability of `U(poly k)` is that of `U(body k)` (affine invariance). -/
theorem cm_iff (hk : 3 ≤ k) (ho : Odd k) (n : ℕ) :
    CompletelyMixable n (unifSet (poly k)) ↔ CompletelyMixable n (unifSet (body k)) := by
  have := haar_slice
  rw [poly_eq_image hk ho]
  exact Combined.completelyMixable_unifSet_image_iff _ _ _ _

/-! ### The mean level -/

/-- The unnormalised density of the level, `∏_j r_j ^ 1 = r`. -/
abbrev rho (k : ℕ) : ℝ → ℝ := ScaledB.prodDens (fun _ : Fin 1 => rprof k) fun _ => 1

lemma rho_eq (s : ℝ) : rho k s = rprof k s := by simp [rho, ScaledB.prodDens]

lemma rho_continuous (hk : 3 ≤ k) : Continuous (rho k) := by
  have : rho k = rprof k := funext rho_eq
  rw [this]; exact rprof_continuous hk

/-- **The level of the centroid**: the mean level of `U(body k)` is
`s̄ = cos(π/k)/(1 + cos(π/k))` (inradius over inradius plus circumradius), because the
centroid of `poly k` is `0` (`PolyB.centroid_poly`). -/
theorem sbar_eq (hk : 3 ≤ k) (ho : Odd k) :
    ∫ s, s ∂ScaledB.levLaw (rho k) = cos (π / k) / (1 + cos (π / k)) := by
  have := haar_slice
  have hρc := rho_continuous hk
  have hρpos : ∀ s ∈ Ioo (0:ℝ) 1, 0 < rho k s := fun s hs => by
    rw [rho_eq]; exact rprof_pos hk ho hs
  have := ScaledB.isProbabilityMeasure_levLaw hρc hρpos
  set ν := ScaledB.levLaw (rho k) with hν
  set F : Set (Fin 1 → ℝ) := univ.pi fun _ => Icc (-1:ℝ) 1 with hFdef
  have hF : IsCompact F := isCompact_univ_pi fun _ => isCompact_Icc
  have hFi : (interior F).Nonempty := by
    rw [hFdef, interior_pi_set finite_univ]
    exact univ_pi_nonempty_iff.2 fun _ => by
      rw [interior_Icc]; exact ⟨0, by norm_num, by norm_num⟩
  have hF0 : volume F ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hFi).ne'
  have hFt : volume F ≠ ⊤ := hF.measure_lt_top.ne
  have := isProbabilityMeasure_unifSet hF0 hFt
  have hDc : Continuous fun p : ℝ × (Fin 1 → ℝ) =>
      ScaledB.diagMap (V := fun _ : Fin 1 => ℝ) (fun _ => rprof k) p.1 p.2 :=
    ScaledB.continuous_diagMap fun _ => rprof_continuous hk
  have hcc : Continuous fun s : ℝ => (0 : Fin 1 → ℝ) + s • (0 : Fin 1 → ℝ) := by
    fun_prop
  have hU : unifSet (body k) = ScaledB.sliceLaw ν (unifSet F)
      (ScaledB.diagMap (V := fun _ : Fin 1 => ℝ) fun _ => rprof k)
      (fun s => (0 : Fin 1 → ℝ) + s • (0 : Fin 1 → ℝ)) := by
    refine ScaledB.unifSet_bodyL_eq hDc hcc hF hFi hρc hρpos fun s hs T => ?_
    have := ScaledB.volume_image_diag (V := fun _ : Fin 1 => ℝ) (fun _ => rprof k s)
      (fun _ => rprof_nonneg hk ho hs) T
    rw [show ScaledB.diagMap (V := fun _ : Fin 1 => ℝ) (fun _ => rprof k) s =
      fun y j => rprof k s • y j from rfl, this]
    simp [rho, ScaledB.prodDens]
  have hint : Integrable id (unifSet (poly k)) :=
    Room.unifSet_integrable (isCompact_poly hk) (volume_poly_pos k)
  have h0 : ∫ z, (z : ℂ).re ∂unifSet (poly k) = 0 := by
    have h1 := integral_re hint
    have hc := centroid_poly hk
    rw [Room.centroid] at hc
    simpa [hc] using h1
  have hsec := ScaledB.measurable_secL hDc.measurable hcc.measurable
  rw [poly_eq_image hk ho, Combined.unifSet_image_affine, hU, ScaledB.sliceLaw,
    Measure.map_map (by fun_prop) hsec,
    integral_map (by fun_prop) (by fun_prop)] at h0
  have e : ∀ p : ℝ × (Fin 1 → ℝ),
      (((fun x => 1 + axisEquiv k hk x) ∘ ScaledB.secL
        (ScaledB.diagMap (V := fun _ : Fin 1 => ℝ) fun _ => rprof k)
        (fun s => (0 : Fin 1 → ℝ) + s • (0 : Fin 1 → ℝ))) p).re = 1 - hgt k * p.1 := by
    intro p
    simp only [Function.comp, Complex.add_re, Complex.one_re, axisEquiv_re, ScaledB.secL]
    ring
  simp only [e] at h0
  rw [integral_fun_fst (f := fun s => 1 - hgt k * s)] at h0
  have hI : Integrable (fun s : ℝ => s) ν :=
    ScaledB.integrable_of_ae_Icc (ScaledB.levLaw_ae_mem _)
  rw [integral_sub (integrable_const 1) (hI.const_mul _), integral_const, integral_const_mul]
    at h0
  simp only [probReal_univ, one_smul] at h0
  have hc := cos_pik_pos hk
  have hcm := circ_mul hk
  have hh := hgt_pos hk
  have hs : ∫ s, s ∂ν = 1 / hgt k := by
    field_simp; linarith
  rw [hs, hgt, div_eq_div_iff (by linarith [circ_pos hk]) (by linarith)]
  linarith

/-! ### The maximum of the profile for `k = 5, 7` -/

section Vertex

variable (hk5 : 5 ≤ k) (hk8 : k ≤ 8) (ho : Odd k)
include hk5 hk8 ho

omit ho in
lemma one_mem_idx : 1 ∈ idx k := mem_idx.2 ⟨le_rfl, by omega⟩
omit ho in
lemma two_mem_idx : 2 ∈ idx k := mem_idx.2 ⟨by norm_num, by omega⟩

/-- The vertex `sec(π/k) e^{3πi/k}` lies on the sides `1` and `2`. -/
lemma gs_vertex {j : ℕ} (hj : j = 1 ∨ j = 2) :
    gs k j (circ k * cos (3 * π / k)) = circ k * sin (3 * π / k) := by
  have hk : 3 ≤ k := by omega
  have hjm : j ∈ idx k := by
    rcases hj with rfl | rfl
    · exact one_mem_idx hk5 hk8
    · exact two_mem_idx hk5 hk8
  have hs := sin_th_pos hk ho hjm
  have hcm := circ_mul hk
  have hcos : cos (3 * π / k - th k j) = cos (π / k) := by
    rcases hj with rfl | rfl
    · congr 1; rw [th]; push_cast; ring
    · rw [show 3 * π / k - th k 2 = -(π / k) by rw [th]; push_cast; ring, cos_neg]
  rw [cos_sub] at hcos
  rw [gs, div_eq_iff hs.ne']
  linear_combination (-circ k) * hcos - hcm

/-- **The maximum of the profile** (upper bound): for `k = 5, 7`,
`r(s) ≤ sec(π/k) sin(3π/k)`, the height of the vertex `sec(π/k) e^{3πi/k}`. -/
theorem rprof_le_vertex (s : ℝ) : rprof k s ≤ circ k * sin (3 * π / k) := by
  have hk : 3 ≤ k := by omega
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have h8 : (k:ℝ) ≤ 8 := by exact_mod_cast hk8
  have hk0 := kpos hk
  have hp := pi_pos
  rw [rprof_eq hk]
  set x0 := circ k * cos (3 * π / k)
  rcases le_or_gt x0 (xs k s) with hx | hx
  · refine (Finset.inf'_le _ (one_mem_idx hk5 hk8)).trans ?_
    rw [← gs_vertex hk5 hk8 ho (Or.inl rfl)]
    have hc : 0 ≤ cos (th k 1) := by
      apply cos_nonneg_of_mem_Icc
      constructor
      · linarith [th_pos hk (one_mem_idx hk5 hk8)]
      · rw [th, div_le_iff₀ hk0]; push_cast; nlinarith
    rw [gs, gs]
    exact div_le_div_of_nonneg_right (by nlinarith)
      (sin_th_pos hk ho (one_mem_idx hk5 hk8)).le
  · refine (Finset.inf'_le _ (two_mem_idx hk5 hk8)).trans ?_
    rw [← gs_vertex hk5 hk8 ho (Or.inr rfl)]
    have hc : cos (th k 2) ≤ 0 := by
      apply cos_nonpos_of_pi_div_two_le_of_le
      · rw [th, le_div_iff₀ hk0]; push_cast; nlinarith
      · linarith [th_lt_pi hk ho (two_mem_idx hk5 hk8)]
    rw [gs, gs]
    exact div_le_div_of_nonneg_right (by nlinarith)
      (sin_th_pos hk ho (two_mem_idx hk5 hk8)).le

/-- **The maximum of the profile** (attained): for `k = 5, 7` the bound of `rprof_le_vertex` is
attained at the level of the vertex `sec(π/k) e^{3πi/k}`, so
`max r = sec(π/k) sin(3π/k)` (`= sec(π/5) sin(2π/5)` for `k = 5`). -/
theorem rprof_vertex : ∃ s ∈ Icc (0:ℝ) 1, rprof k s = circ k * sin (3 * π / k) := by
  have hk : 3 ≤ k := by omega
  have hk0 := kpos hk
  have hp := pi_pos
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hcm := circ_mul hk
  have hcp := circ_pos hk
  have hh := hgt_pos hk
  set x0 := circ k * cos (3 * π / k)
  have hlo : π / k ≤ 3 * π / k := by
    rw [div_le_div_iff_of_pos_right hk0]; linarith
  have hhi : 3 * π / k ≤ π := by rw [div_le_iff₀ hk0]; nlinarith
  have hx1 : x0 ≤ 1 := by
    have := cos_le_cos_of_nonneg_of_le_pi (pik_pos hk).le hhi hlo
    nlinarith
  have hx2 : -circ k ≤ x0 := by
    have := neg_one_le_cos (3 * π / k)
    nlinarith
  refine ⟨(1 - x0) / hgt k, ⟨div_nonneg (by linarith) hh.le, ?_⟩, ?_⟩
  · rw [div_le_one hh, hgt]; linarith
  apply le_antisymm (rprof_le_vertex hk5 hk8 ho _)
  rw [rprof_eq hk, xs_inv hk]
  refine Finset.le_inf' _ _ fun j hj => ?_
  have hs := sin_th_pos hk ho hj
  have hjm := mem_idx.1 hj
  -- the vertex satisfies the constraint of the side `j`
  have hcj : cos (3 * π / k - th k j) ≤ cos (π / k) := by
    rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h2
    · exact le_of_eq (by congr 1; rw [th]; push_cast; ring)
    · have hj2 : (2:ℝ) ≤ j := by exact_mod_cast h2
      have hjk : 2 * (j:ℝ) + 1 ≤ k := by
        have := two_half ho
        have : (j:ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hjm.2
        linarith
      rw [show 3 * π / k - th k j = -((2 * j - 3) * π / k) by rw [th]; ring, cos_neg]
      apply cos_le_cos_of_nonneg_of_le_pi (pik_pos hk).le
      · rw [div_le_iff₀ hk0]; nlinarith
      · rw [div_le_div_iff_of_pos_right hk0]; nlinarith
  rw [cos_sub] at hcj
  rw [gs, le_div_iff₀ hs]
  nlinarith [mul_le_mul_of_nonneg_left hcj hcp.le]

end Vertex

/-! ### Corollary 80 (b) for the pentagon and the heptagon -/

lemma sin_three_pik (k : ℕ) :
    sin (3 * π / k) = sin (π / k) * (4 * cos (π / k) ^ 2 - 1) := by
  rw [show 3 * π / k = 3 * (π / k) by ring, sin_three_mul]
  linear_combination (-4 * sin (π / k)) * sin_sq_add_cos_sq (π / k)

/-- The constant of Corollary 80 (b): with `M = max r = sec(π/k) sin(3π/k)` and
`s̄ = cos(π/k)/(1 + cos(π/k))`, `2M/ℓ(s̄) = 2 sin(3π/k)(1 + cos(π/k))/sin(π/k)
= 2(4cos²(π/k) - 1)(1 + cos(π/k))`. -/
theorem ratio_eq (hk : 3 ≤ k) (ho : Odd k) :
    let sbar := cos (π / k) / (1 + cos (π / k))
    2 * (circ k * sin (3 * π / k)) / ((1 - sbar) * rprof k 0 + sbar * rprof k 1) =
        2 * sin (3 * π / k) * (1 + cos (π / k)) / sin (π / k) ∧
      2 * sin (3 * π / k) * (1 + cos (π / k)) / sin (π / k) =
        2 * (4 * cos (π / k) ^ 2 - 1) * (1 + cos (π / k)) := by
  intro sbar
  have hc := cos_pik_pos hk
  have hs := sin_pik_pos hk
  have hcm := circ_mul hk
  rw [rprof_zero hk ho, rprof_one hk ho, tan_eq_sin_div_cos]
  have hcirc : circ k = 1 / cos (π / k) := rfl
  have key : ∀ c s S : ℝ, 0 < c → 0 < s →
      2 * (1 / c * S) / ((1 - c / (1 + c)) * (s / c) + c / (1 + c) * 0) =
        2 * S * (1 + c) / s := by
    intro c s S hc hs
    have := hs.ne'
    have : 1 + c ≠ 0 := by linarith
    have e : (1 - c / (1 + c)) * (s / c) + c / (1 + c) * 0 = s / (c * (1 + c)) := by
      field_simp; ring
    rw [e]
    field_simp
  constructor
  · simp only [sbar, hcirc]
    exact key _ _ _ hc hs
  · rw [sin_three_pik]
    field_simp

/-- **Corollary 80 (b)** for the odd polygons with `k = 5, 7`: `U(poly k)` is `n`-completely
mixable for every `n ≥ max(3, 2(4cos²(π/k) - 1)(1 + cos(π/k)))`, the constant
`2 max r/ℓ(s̄)` of the slicing perpendicular to the axis of symmetry through the vertex
`-sec(π/k)`. -/
theorem cor80b_odd (hk5 : 5 ≤ k) (hk8 : k ≤ 8) (ho : Odd k) (n : ℕ)
    (hn : max 3 (2 * (4 * cos (π / k) ^ 2 - 1) * (1 + cos (π / k))) ≤ (n : ℝ)) :
    CompletelyMixable n (unifSet (poly k)) := by
  have hk : 3 ≤ k := by omega
  rw [cm_iff hk ho]
  have hsb := sbar_eq hk ho
  simp only [rho] at hsb
  have hl : 0 < (1 - ∫ s, s ∂ScaledB.levLaw
      (ScaledB.prodDens (fun _ : Fin 1 => rprof k) fun _ => 1)) * rprof k 0 +
      (∫ s, s ∂ScaledB.levLaw (ScaledB.prodDens (fun _ : Fin 1 => rprof k) fun _ => 1)) *
        rprof k 1 := by
    rw [hsb, rprof_one hk ho, rprof_zero hk ho]
    have hc := cos_pik_pos hk
    have : 1 - cos (π / k) / (1 + cos (π / k)) = 1 / (1 + cos (π / k)) := by
      field_simp; ring
    rw [this, mul_zero, add_zero]
    exact mul_pos (by positivity) (tan_pik_pos hk)
  have h := Bridges.cor80b (rprof_continuous hk)
    ((rprof_concave hk).subset (subset_univ _) (convex_Icc 0 1))
    (fun s hs => rprof_nonneg hk ho hs) (fun s hs => rprof_pos hk ho hs) 0 0
    (fun s _ => rprof_le_vertex hk5 hk8 ho s) hl
  refine h.2 n ?_
  have hr := ratio_eq hk ho
  simp only at hr
  rw [hsb, hr.1, hr.2]
  exact hn

/-- The pentagon constant: `2(4cos²(π/5) - 1)(1 + cos(π/5)) = (5 + 3√5)/2 < 6`. -/
theorem pentagon_ratio :
    2 * (4 * cos (π / 5) ^ 2 - 1) * (1 + cos (π / 5)) = (5 + 3 * √5) / 2 ∧
      (5 + 3 * √5) / 2 < 6 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h5p : 0 < √5 := sqrt_pos.2 (by norm_num)
  rw [cos_pi_div_five]
  constructor
  · ring_nf; rw [h5]; ring_nf
    have h3 : √5 ^ 3 = 5 * √5 := by rw [pow_succ, h5]
    rw [h3]; ring
  · nlinarith [sq_nonneg (√5 - 7 / 3)]

/-- **Corollary 80 (b), the pentagon**: `U(P₅)` is `n`-completely mixable for every `n ≥ 6`. -/
theorem pentagon_ge_six : ∀ n : ℕ, 6 ≤ n → CompletelyMixable n (unifSet (poly 5)) := by
  intro n hn
  refine cor80b_odd (by norm_num) (by norm_num) (by decide) n ?_
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have := pentagon_ratio
  push_cast
  rw [this.1]
  exact max_le (by linarith) (by linarith [this.2])

/-- **Remark 81, the pentagon**: `U(P₅)` is `n`-completely mixable for every `n ≥ 5` (the
rotation of order `5` and Corollary 80 (b)). -/
theorem pentagon_ge_five : ∀ n : ℕ, 5 ≤ n → CompletelyMixable n (unifSet (poly 5)) :=
  ScaledB.rem81_pentagon (cm_self (by norm_num)) pentagon_ge_six

/-- `cos(π/7) < 0.9016`, from `|cos x - (1 - x²/2)| ≤ (5/96) x⁴` and `3.14 < π < 3.15`. -/
lemma cos_pi_seven_lt : cos (π / 7) < 0.9016 := by
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have hx0 : 0 ≤ π / 7 := by positivity
  have hx1 : |π / 7| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hb := cos_bound hx1
  rw [abs_of_nonneg hx0] at hb
  have hlo : (3.14 / 7 : ℝ) ≤ π / 7 := by linarith
  have hhi : π / 7 ≤ (3.15 / 7 : ℝ) := by linarith
  have h2 : (3.14 / 7 : ℝ) ^ 2 ≤ (π / 7) ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
  have h4 : (π / 7) ^ 4 ≤ (3.15 / 7 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hhi 4
  have := (abs_le.1 hb).2
  norm_num at h2 h4 ⊢
  nlinarith

/-- `cos(π/7) > 0.89`. -/
lemma cos_pi_seven_gt : 0.89 < cos (π / 7) := by
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have hx0 : 0 ≤ π / 7 := by positivity
  have hx1 : |π / 7| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hb := cos_bound hx1
  rw [abs_of_nonneg hx0] at hb
  have hhi : π / 7 ≤ (3.15 / 7 : ℝ) := by linarith
  have h2 : (π / 7) ^ 2 ≤ (3.15 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hhi 2
  have h4 : (π / 7) ^ 4 ≤ (3.15 / 7 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hhi 4
  have := (abs_le.1 hb).1
  norm_num at h2 h4 ⊢
  nlinarith

/-- **The heptagon constant**:
`2 sin(3π/7)(1 + cos(π/7))/sin(π/7) = 2(4cos²(π/7) - 1)(1 + cos(π/7)) < 8.57 < 9`
(the value is about `8.5429`). -/
theorem heptagon_ratio_lt :
    2 * sin (3 * π / 7) * (1 + cos (π / 7)) / sin (π / 7) =
        2 * (4 * cos (π / 7) ^ 2 - 1) * (1 + cos (π / 7)) ∧
      2 * (4 * cos (π / 7) ^ 2 - 1) * (1 + cos (π / 7)) < 8.57 := by
  have h := (ratio_eq (k := 7) (by norm_num) (by decide)).2
  push_cast at h
  refine ⟨h, ?_⟩
  have h1 := cos_pi_seven_lt
  have h2 := cos_pi_seven_gt
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]

/-- **Corollary 80 (b), the heptagon**: `U(P₇)` is `n`-completely mixable for every `n ≥ 9`. -/
theorem heptagon_ge_nine : ∀ n : ℕ, 9 ≤ n → CompletelyMixable n (unifSet (poly 7)) := by
  intro n hn
  refine cor80b_odd (by norm_num) (by norm_num) (by decide) n ?_
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have := heptagon_ratio_lt.2
  push_cast
  exact max_le (by linarith) (by linarith)

end Mixes.PolySlice
