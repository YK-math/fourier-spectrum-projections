module

public import FourierSpectrum.Osc

/-!
# The quadratic surface and the frequencies used in the two estimates

Points of the parameter space are pairs `(x, y)` with `x, y ∈ ℝ^m`, and the surface is
`(x, y, |x|², |y|², ⟨x, y⟩)` in `ℝ^(2m+3)`.
-/

@[expose] public section

open MeasureTheory Module Metric Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FourierSpectrum

/-- `ℝ^m`. -/
abbrev Y (m : ℕ) := EuclideanSpace ℝ (Fin m)
/-- The parameter space `ℝ^m × ℝ^m` with its Euclidean norm. -/
abbrev Par (m : ℕ) := WithLp 2 (Y m × Y m)
/-- The ambient space `(ℝ^m × ℝ^m) × ℝ³` with its Euclidean norm. -/
abbrev Amb (m : ℕ) := WithLp 2 (Par m × EuclideanSpace ℝ (Fin 3))

variable {m : ℕ}

/-- A pair in the parameter space. -/
abbrev mk (x y : Y m) : Par m := WithLp.toLp 2 (x, y)
/-- A point of the ambient space. -/
abbrev am (b : Par m) (p r q : ℝ) : Amb m := WithLp.toLp 2 (b, !₂[p, r, q])

lemma mk_fst (x y : Y m) : (mk x y).fst = x := rfl
lemma mk_snd (x y : Y m) : (mk x y).snd = y := rfl

/-- The quadratic surface `(x, y) ↦ (x, y, |x|², |y|², ⟨x, y⟩)`. -/
noncomputable def surf (X : Par m) : Amb m := am X (‖X.fst‖ ^ 2) (‖X.snd‖ ^ 2) ⟪X.fst, X.snd⟫

lemma le_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  abs_le_of_sq_le_sq h hb |> (le_abs_self a).trans

lemma inner_par (a b : Par m) : ⟪a, b⟫ = ⟪a.fst, b.fst⟫ + ⟪a.snd, b.snd⟫ := by
  rw [WithLp.prod_inner_apply]; rfl

lemma inner_amb (v w : Amb m) : ⟪v, w⟫ = ⟪v.fst, w.fst⟫ + (v.snd 0 * w.snd 0 +
    v.snd 1 * w.snd 1 + v.snd 2 * w.snd 2) := by
  rw [WithLp.prod_inner_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma normsq_par (a : Par m) : ‖a‖ ^ 2 = ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_par]

lemma normsq_amb (v : Amb m) : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + (v.snd 0 ^ 2 + v.snd 1 ^ 2 +
    v.snd 2 ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_amb]; ring

lemma fst_le (a : Par m) : ‖a.fst‖ ≤ ‖a‖ := by
  refine le_of_sq_le_sq' ?_ (norm_nonneg _)
  rw [normsq_par]; nlinarith [sq_nonneg ‖a.snd‖]
lemma snd_le (a : Par m) : ‖a.snd‖ ≤ ‖a‖ := by
  refine le_of_sq_le_sq' ?_ (norm_nonneg _)
  rw [normsq_par]; nlinarith [sq_nonneg ‖a.fst‖]
lemma par_le (a : Par m) : ‖a‖ ≤ ‖a.fst‖ + ‖a.snd‖ := by
  refine le_of_sq_le_sq' ?_ (by positivity)
  rw [normsq_par]; nlinarith [norm_nonneg a.fst, norm_nonneg a.snd]
lemma amb_fst_le (v : Amb m) : ‖v.fst‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq' ?_ (norm_nonneg _)
  rw [normsq_amb]; nlinarith [sq_nonneg (v.snd 0), sq_nonneg (v.snd 1), sq_nonneg (v.snd 2)]
lemma amb_snd_le (v : Amb m) (i : Fin 3) : |v.snd i| ≤ ‖v‖ := by
  refine le_of_sq_le_sq' ?_ (norm_nonneg _)
  rw [normsq_amb, sq_abs]
  have := sq_nonneg (v.snd 0); have := sq_nonneg (v.snd 1); have := sq_nonneg (v.snd 2)
  have := sq_nonneg ‖v.fst‖
  fin_cases i <;> simp <;> nlinarith
lemma amb_le (v : Amb m) : ‖v‖ ≤ ‖v.fst‖ + (|v.snd 0| + |v.snd 1| + |v.snd 2|) := by
  refine le_of_sq_le_sq' ?_ (by positivity)
  rw [normsq_amb, ← sq_abs (v.snd 0), ← sq_abs (v.snd 1), ← sq_abs (v.snd 2)]
  have := norm_nonneg v.fst; have := abs_nonneg (v.snd 0); have := abs_nonneg (v.snd 1)
  have := abs_nonneg (v.snd 2)
  have : 0 ≤ ‖v.fst‖ * (|v.snd 0| + |v.snd 1| + |v.snd 2|) := by positivity
  have : 0 ≤ |v.snd 0| * |v.snd 1| := by positivity
  have : 0 ≤ |v.snd 0| * |v.snd 2| := by positivity
  have : 0 ≤ |v.snd 1| * |v.snd 2| := by positivity
  nlinarith

lemma surf_norm_le {X : Par m} (hX : ‖X‖ ≤ 1) : ‖surf X‖ ≤ 4 := by
  refine (amb_le _).trans ?_
  have h1 := (fst_le X).trans hX
  have h2 := (snd_le X).trans hX
  have h3 := abs_real_inner_le_norm X.fst X.snd
  have := norm_nonneg X.fst; have := norm_nonneg X.snd
  simp only [surf, PiLp.toLp_apply]
  simp
  nlinarith

lemma surf_continuous : Continuous (surf (m := m)) := by
  unfold surf am
  fun_prop

/-! ### The quadratic form -/

lemma par_ext {a b : Par m} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- The symmetric linear map of the form `p|x|² + r|y|² + q⟨x, y⟩`. -/
noncomputable def qlin (p r q : ℝ) : Par m →ₗ[ℝ] Par m :=
    { toFun := fun X => mk (p • X.fst + (q / 2) • X.snd) ((q / 2) • X.fst + r • X.snd)
      map_add' := fun a b => by
        refine par_ext ?_ ?_
        · change p • (a.fst + b.fst) + (q / 2) • (a.snd + b.snd) =
            (p • a.fst + (q / 2) • a.snd) + (p • b.fst + (q / 2) • b.snd)
          module
        · change (q / 2) • (a.fst + b.fst) + r • (a.snd + b.snd) =
            ((q / 2) • a.fst + r • a.snd) + ((q / 2) • b.fst + r • b.snd)
          module
      map_smul' := fun c a => by
        refine par_ext ?_ ?_
        · change p • (c • a.fst) + (q / 2) • (c • a.snd) = c • (p • a.fst + (q / 2) • a.snd)
          module
        · change (q / 2) • (c • a.fst) + r • (c • a.snd) = c • ((q / 2) • a.fst + r • a.snd)
          module }

/-- `qlin` as a continuous linear map. -/
noncomputable def qop (p r q : ℝ) : Par m →L[ℝ] Par m where
  toLinearMap := qlin p r q
  cont := by
    change Continuous fun X : Par m =>
      mk (p • X.fst + (q / 2) • X.snd) ((q / 2) • X.fst + r • X.snd)
    fun_prop

lemma qop_apply (p r q : ℝ) (X : Par m) : qop p r q X =
    mk (p • X.fst + (q / 2) • X.snd) ((q / 2) • X.fst + r • X.snd) := rfl

lemma qop_symm (p r q : ℝ) (X Z : Par m) : ⟪qop p r q X, Z⟫ = ⟪X, qop p r q Z⟫ := by
  simp only [qop_apply, inner_par, mk_fst, mk_snd, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right]
  simp; ring

lemma qop_norm_le (p r q : ℝ) : ‖qop (m := m) p r q‖ ≤ |p| + |r| + |q| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  rw [qop_apply]
  refine (par_le _).trans ?_
  have h1 := fst_le X
  have h2 := snd_le X
  calc _ ≤ (|p| * ‖X.fst‖ + |q / 2| * ‖X.snd‖) + (|q / 2| * ‖X.fst‖ + |r| * ‖X.snd‖) := by
        refine add_le_add ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_) <;>
        simp only [norm_smul, Real.norm_eq_abs] <;> exact le_rfl
    _ ≤ (|p| * ‖X‖ + |q / 2| * ‖X‖) + (|q / 2| * ‖X‖ + |r| * ‖X‖) := by gcongr
    _ = _ := by rw [abs_div, abs_two]; ring

lemma inner_surf (w : Amb m) (X : Par m) :
    ⟪w, surf X⟫ = ph w.fst (qop (w.snd 0) (w.snd 1) (w.snd 2)) X := by
  rw [inner_amb, ph, qop_apply]
  congr 1
  simp only [inner_par, mk_fst, mk_snd, inner_add_left, inner_smul_left, surf]
  simp [real_inner_comm X.fst X.snd]
  ring

/-- Near trace zero the quadratic form is non-degenerate. -/
lemma qop_ge {p r q s : ℝ} (hs : s = |p| + |r| + |q|) (h : |p + r| ≤ 13 / 100 * s) (X : Par m) :
    s / 10 * ‖X‖ ≤ ‖qop p r q X‖ := by
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  refine le_of_sq_le_sq' ?_ (norm_nonneg _)
  have e1 : ‖qop p r q X‖ ^ 2 = (p ^ 2 + q ^ 2 / 4) * ‖X.fst‖ ^ 2 +
      (r ^ 2 + q ^ 2 / 4) * ‖X.snd‖ ^ 2 + (p + r) * q * ⟪X.fst, X.snd⟫ := by
    rw [normsq_par, qop_apply]
    simp only [mk_fst, mk_snd, ← real_inner_self_eq_norm_sq, inner_add_left, inner_smul_left,
      inner_add_right,
      inner_smul_right]
    simp [real_inner_comm X.fst X.snd]
    ring
  have hq : |q| ≤ s := by rw [hs]; linarith [abs_nonneg p, abs_nonneg r]
  have h3 := abs_real_inner_le_norm X.fst X.snd
  have h4 : |(p + r) * q * ⟪X.fst, X.snd⟫| ≤ 13 / 100 * s * s * (‖X.fst‖ * ‖X.snd‖) := by
    rw [abs_mul, abs_mul]; gcongr
  have h5 := (abs_le.1 h4).1
  have key : ∀ a b : ℝ, |a| + |b| + |q| = s → |a + b| ≤ 13 / 100 * s →
      9 / 100 * s ^ 2 ≤ a ^ 2 + q ^ 2 / 4 := by
    intro a b h1 h2
    have h6 : |b| ≤ |a| + 13 / 100 * s := by
      have := abs_sub (a + b) a
      rw [show a + b - a = b by ring] at this
      linarith
    have h7 : 87 / 100 * s ≤ 2 * |a| + |q| := by linarith
    have h8 : (87 / 100 * s) ^ 2 ≤ (2 * |a| + |q|) ^ 2 := by gcongr
    have := sq_nonneg (2 * |a| - |q|)
    rw [← sq_abs a, ← sq_abs q]
    nlinarith
  have k1 := key p r hs.symm h
  have k2 := key r p (by rw [hs]; ring) (by rwa [add_comm])
  rw [e1, mul_pow, normsq_par]
  have x1 := sq_nonneg ‖X.fst‖
  have x2 := sq_nonneg ‖X.snd‖
  have x3 : ‖X.fst‖ * ‖X.snd‖ ≤ (‖X.fst‖ ^ 2 + ‖X.snd‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖X.fst‖ - ‖X.snd‖)]
  have m1 := mul_le_mul_of_nonneg_right k1 x1
  have m2 := mul_le_mul_of_nonneg_right k2 x2
  have m3 := mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ 13 / 100 * s * s)
  have m4 : 0 ≤ s ^ 2 * (‖X.fst‖ ^ 2 + ‖X.snd‖ ^ 2) := by positivity
  nlinarith

/-! ### The correcting function -/

/-- The frequency `(-2t, -2ht, 1, h², 2h)`. -/
noncomputable def freq (t : Y m) (h : ℝ) : Amb m :=
  am (mk ((-2 : ℝ) • t) ((-2 * h) • t)) 1 (h ^ 2) (2 * h)

/-- The defining identity: the phase is a square up to a term depending only on `t`. -/
lemma freq_surf (t : Y m) (h : ℝ) (X : Par m) :
    ⟪freq t h, surf X⟫ + ‖t‖ ^ 2 = ‖t - X.fst - h • X.snd‖ ^ 2 := by
  rw [inner_amb]
  simp only [freq, surf, inner_par, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right]
  simp [real_inner_comm X.fst X.snd, real_inner_comm t X.fst, real_inner_comm t X.snd,
    inner_smul_left]
  ring

/-- The second reference normal, dual to the coordinate `⟨x, y⟩`. -/
noncomputable def nm : Amb m := am 0 0 0 1

lemma freq_inner (t : Y m) (h : ℝ) (v : Amb m) : ⟪freq t h, v⟫ =
    -2 * ⟪v.fst.fst, t⟫ - 2 * h * ⟪v.fst.snd, t⟫ + v.snd 0 + h ^ 2 * v.snd 1 + 2 * h * v.snd 2 := by
  rw [inner_amb]
  simp only [freq, inner_par, inner_smul_left]
  simp [real_inner_comm t, inner_smul_left]
  ring

lemma near_nm {v : Amb m} {ε : ℝ} (hv : ‖v - nm‖ ≤ ε) : ‖v.fst.fst‖ ≤ ε ∧ ‖v.fst.snd‖ ≤ ε ∧
    |v.snd 0| ≤ ε ∧ |v.snd 1| ≤ ε ∧ |v.snd 2 - 1| ≤ ε := by
  have h1 := (amb_fst_le (v - nm)).trans hv
  have h2 := fun i => (amb_snd_le (v - nm) i).trans hv
  have e : (v - nm).fst = v.fst := by simp [nm]
  rw [e] at h1
  refine ⟨(fst_le _).trans h1, (snd_le _).trans h1, ?_, ?_, ?_⟩
  · simpa [nm] using h2 0
  · simpa [nm] using h2 1
  · simpa [nm] using h2 2

/-- For normals close to `nm` the frequency can be corrected into the hyperplane, by a function
with small Lipschitz constant. -/
theorem exists_corr {v : Amb m} {ε : ℝ} (hε : ε ≤ 1 / 100) (hv : ‖v - nm‖ ≤ ε) :
    ∃ H : Y m → ℝ, LipschitzWith (Real.toNNReal (8 * ε)) H ∧ (∀ t, ‖t‖ ≤ 4 → |H t| ≤ 1) ∧
      ∀ t, ‖t‖ ≤ 4 → ⟪freq t (H t), v⟫ = 0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := near_nm hv
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hv
  have c3 := abs_le.1 a3
  have c4 := abs_le.1 a4
  have c5 := abs_le.1 a5
  have hi : ∀ w : Y m, ‖w‖ ≤ ε → ∀ t : Y m, |⟪w, t⟫| ≤ ε * ‖t‖ := fun w hw t =>
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have ex : ∀ t : Y m, ‖t‖ ≤ 4 → ∃ h ∈ Icc (-1 : ℝ) 1, ⟪freq t h, v⟫ = 0 := by
    intro t ht
    have b1 := abs_le.1 ((hi _ a1 t).trans (by gcongr : _ ≤ ε * 4))
    have b2 := abs_le.1 ((hi _ a2 t).trans (by gcongr : _ ≤ ε * 4))
    have hc : ContinuousOn (fun h => ⟪freq t h, v⟫) (Icc (-1 : ℝ) 1) := by
      simp_rw [freq_inner]; fun_prop
    have := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
    refine this ⟨?_, ?_⟩ <;> simp only [freq_inner] <;> nlinarith
  choose! h hh1 hh2 using ex
  have hL : LipschitzOnWith (Real.toNNReal (8 * ε)) h (closedBall (0 : Y m) 4) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
    have ht : ‖t‖ ≤ 4 := by simpa using ht
    have ht' : ‖t'‖ ≤ 4 := by simpa using ht'
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, dist_eq_norm]
    have e1 := hh2 t ht
    have e2 := hh2 t' ht'
    rw [freq_inner] at e1 e2
    have k1 := hh1 t ht
    have k2 := hh1 t' ht'
    set z := h t - h t' with hz
    have d1 := hi _ a1 (t - t')
    have d2 := hi _ a2 (t - t')
    have d3 := (hi _ a2 t').trans (by gcongr : _ ≤ ε * 4)
    have eq : 2 * v.snd 2 * z = 2 * ⟪v.fst.fst, t - t'⟫ + 2 * h t * ⟪v.fst.snd, t - t'⟫ +
        2 * z * ⟪v.fst.snd, t'⟫ - z * (h t + h t') * v.snd 1 := by
      rw [inner_sub_right, inner_sub_right, hz]; linear_combination e1 - e2
    have n1 : |2 * v.snd 2 * z| ≤ 2 * (ε * ‖t - t'‖) + 2 * 1 * (ε * ‖t - t'‖) +
        2 * |z| * (ε * 4) + |z| * 2 * ε := by
      rw [eq]
      have q1 : |h t| ≤ 1 := abs_le.2 k1
      have q2 : |h t + h t'| ≤ 2 := abs_le.2 ⟨by linarith [k1.1, k2.1], by linarith [k1.2, k2.2]⟩
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · rw [abs_mul, abs_two]; gcongr
      · rw [abs_mul, abs_mul, abs_two]; gcongr
      · rw [abs_mul, abs_mul, abs_two]; gcongr
      · rw [abs_mul, abs_mul]; gcongr
    rw [abs_mul, abs_mul, abs_two, abs_of_pos (by linarith : 0 < v.snd 2)] at n1
    have := abs_nonneg z
    have := mul_nonneg hε0 (norm_nonneg (t - t'))
    nlinarith
  obtain ⟨H, hH1, hH2⟩ := hL.extend_real
  refine ⟨H, hH1, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← hH2 (by simpa using ht)]; exact abs_le.2 (hh1 t ht)
  · rw [← hH2 (by simpa using ht)]; exact hh2 t ht

/-- The zero of `t ↦ t - x - H(t) y`. -/
theorem exists_centre {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100) {H : Y m → ℝ}
    (hH : LipschitzWith (Real.toNNReal (8 * ε)) H) (h1 : ∀ t, ‖t‖ ≤ 4 → |H t| ≤ 1)
    {X : Par m} (hX : ‖X‖ ≤ 1) : ∃ t₀ : Y m, ‖t₀‖ ≤ 3 ∧
      ∀ t, ‖(t - X.fst - H t • X.snd) - (t - t₀)‖ ≤ 8 * ε * ‖t - t₀‖ := by
  have hx := (fst_le X).trans hX
  have hy := (snd_le X).trans hX
  have hl : ∀ t t', ‖(H t - H t') • X.snd‖ ≤ 8 * ε * ‖t - t'‖ := by
    intro t t'
    have := hH.dist_le_mul t t'
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, dist_eq_norm] at this
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (8 * ε * ‖t - t'‖) * 1 := by gcongr
      _ = _ := mul_one _
  have hc : ContractingWith (Real.toNNReal (8 * ε)) (fun t => X.fst + H t • X.snd) := by
    refine ⟨by rw [Real.toNNReal_lt_one]; linarith, LipschitzWith.of_dist_le_mul fun t t' => ?_⟩
    rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
    have := hl t t'
    rwa [show X.fst + H t • X.snd - (X.fst + H t' • X.snd) = (H t - H t') • X.snd by
      rw [sub_smul]; abel]
  set t₀ := hc.fixedPoint with ht
  have hf : X.fst + H t₀ • X.snd = t₀ := hc.fixedPoint_isFixedPt
  refine ⟨t₀, ?_, fun t => ?_⟩
  · have b0 : |H 0| ≤ 1 := h1 0 (by simp)
    have b1 := hl t₀ 0
    have : ‖t₀‖ ≤ 1 + 1 + 8 * ε * ‖t₀‖ := by
      calc ‖t₀‖ = ‖X.fst + H 0 • X.snd + (H t₀ - H 0) • X.snd‖ := by
            conv_lhs => rw [← hf]
            congr 1; rw [sub_smul]; abel
        _ ≤ ‖X.fst‖ + ‖H 0 • X.snd‖ + ‖(H t₀ - H 0) • X.snd‖ := norm_add₃_le
        _ ≤ 1 + 1 + 8 * ε * ‖t₀‖ := by
            refine add_le_add (add_le_add hx ?_) (by simpa using b1)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_one₀ b0 (norm_nonneg _) hy
    nlinarith [norm_nonneg t₀]
  · have := hl t₀ t
    rw [norm_sub_rev t₀ t] at this
    convert this using 2
    have h' : t₀ - X.fst = H t₀ • X.snd := by rw [sub_eq_iff_eq_add']; exact hf.symm
    rw [sub_smul, ← h']
    abel

/-- Separation of the frequencies. -/
lemma freq_sep {t t' : Y m} {h h' ρ ρ' η : ℝ} (hρ : 1 ≤ ρ) (ht' : ‖t'‖ ≤ 4)
    (hd : ‖ρ • freq t h - ρ' • freq t' h'‖ ≤ η) : |ρ - ρ'| ≤ η ∧ ρ * ‖t - t'‖ ≤ 5 * η := by
  have h1 := (amb_snd_le _ 0).trans hd
  have h2 := ((fst_le _).trans (amb_fst_le _)).trans hd
  have e1 : (ρ • freq t h - ρ' • freq t' h').snd 0 = ρ - ρ' := by simp [freq]
  have e2 : (ρ • freq t h - ρ' • freq t' h').fst.fst = (-2 : ℝ) • (ρ • t - ρ' • t') := by
    simp [freq, smul_sub, smul_smul, mul_comm]
  rw [e1] at h1
  rw [e2, norm_smul] at h2
  norm_num at h2
  refine ⟨h1, ?_⟩
  have h3 : ‖ρ • (t - t')‖ ≤ ‖ρ • t - ρ' • t'‖ + |ρ - ρ'| * ‖t'‖ := by
    rw [show ρ • (t - t') = (ρ • t - ρ' • t') - (ρ - ρ') • t' by
      rw [smul_sub, sub_smul]; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul (ρ - ρ'), Real.norm_eq_abs]
  rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h3
  have h4 : |ρ - ρ'| * ‖t'‖ ≤ η * 4 := by gcongr; exact (abs_nonneg _).trans h1
  linarith [(abs_nonneg _).trans h1]

lemma freq_ge (t : Y m) (h : ℝ) : 1 ≤ ‖freq t h‖ := by
  simpa [freq] using amb_snd_le (freq t h) 0

lemma freq_le {t : Y m} {h : ℝ} (ht : ‖t‖ ≤ 4) (hh : |h| ≤ 1) : ‖freq t h‖ ≤ 20 := by
  refine (amb_le _).trans ?_
  have h1 := par_le (freq t h).fst
  have e1 : ‖(freq t h).fst.fst‖ = 2 * ‖t‖ := by simp [freq, norm_smul]
  have e2 : ‖(freq t h).fst.snd‖ = 2 * |h| * ‖t‖ := by simp [freq, norm_smul]
  have e3 : |(freq t h).snd 0| = 1 := by simp [freq]
  have e4 : |(freq t h).snd 1| = |h| ^ 2 := by simp [freq]
  have e5 : |(freq t h).snd 2| = 2 * |h| := by simp [freq, abs_mul]
  rw [e1, e2] at h1
  rw [e3, e4, e5]
  have : |h| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hh
  have : |h| * ‖t‖ ≤ 1 * 4 := by gcongr
  linarith

end FourierSpectrum
