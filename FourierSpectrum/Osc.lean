module

public import FourierSpectrum.Defs

/-!
# Oscillatory integrals with a quadratic phase
-/

@[expose] public section

open MeasureTheory Module Metric Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FourierSpectrum

/-- `e x = exp (2πi x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

@[simp] lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma e_zero : e 0 = 1 := by simp [e]
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring
lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring
@[fun_prop] lemma contDiff_e {n : ℕ∞ω} : ContDiff ℝ n e := by
  unfold e
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp
@[fun_prop] lemma continuous_e : Continuous e := (contDiff_e (n := 0)).continuous
lemma hasDerivAt_e (x : ℝ) : HasDerivAt e (2 * Real.pi * Complex.I * e x) x := by
  have h : HasDerivAt (fun x : ℝ => (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
      (((2 * Real.pi * 1 : ℝ) : ℂ) * Complex.I) x :=
    (((hasDerivAt_id x).const_mul (2 * Real.pi)).ofReal_comp).mul_const _
  convert! h.cexp using 1
  simp only [e]; push_cast; ring
lemma norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  rw [mul_comm] at this
  simpa [e, abs_mul, abs_of_pos Real.pi_pos] using this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The phase `⟨b, x⟩ + ⟨Q x, x⟩`. -/
noncomputable def ph (b : E) (Q : E →L[ℝ] E) (x : E) : ℝ := ⟪b, x⟫ + ⟪Q x, x⟫

@[fun_prop] lemma contDiff_ph (b : E) (Q : E →L[ℝ] E) {n : ℕ∞ω} : ContDiff ℝ n (ph b Q) := by
  unfold ph
  exact (contDiff_const.inner ℝ contDiff_id).add (Q.contDiff.inner ℝ contDiff_id)
@[fun_prop] lemma continuous_ph (b : E) (Q : E →L[ℝ] E) : Continuous (ph b Q) :=
  (contDiff_ph b Q (n := 0)).continuous

lemma fderiv_ph (b : E) (Q : E →L[ℝ] E) (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (x u : E) :
    fderiv ℝ (ph b Q) x u = ⟪b, u⟫ + 2 * ⟪Q x, u⟫ := by
  have h : HasFDerivAt (ph b Q) _ x :=
    ((innerSL ℝ b).hasFDerivAt (x := x)).add (Q.hasFDerivAt.inner ℝ (hasFDerivAt_id x))
  rw [h.fderiv]
  simp [real_inner_comm, hQ]
  rw [← hQ, real_inner_comm]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The affine factor `1 + 2⟨Q x, u⟩ / β` coming from the derivative of the phase. -/
noncomputable def lin (Q : E →L[ℝ] E) (u : E) (β : ℝ) (x : E) : ℝ := 1 + 2 * ⟪Q x, u⟫ / β

lemma lin_ge {Q : E →L[ℝ] E} {u x : E} {β : ℝ} (hβ : 0 < β) (hu : ‖u‖ = 1) (hQ : ‖Q‖ ≤ β / 8)
    (hx : ‖x‖ < 2) : 1 / 2 ≤ lin Q u β x := by
  have h1 : |⟪Q x, u⟫| ≤ β / 8 * 2 := by
    calc _ ≤ ‖Q x‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Q‖ * ‖x‖) * 1 := by rw [hu]; gcongr; exact Q.le_opNorm x
      _ ≤ _ := by rw [mul_one]; gcongr
  have h2 := (abs_le.1 h1).1
  have : -(1 / 2) ≤ 2 * ⟪Q x, u⟫ / β := by rw [le_div_iff₀ hβ]; linarith
  unfold lin; linarith

/-- Data for repeated integration by parts in the direction `u`. -/
structure Chain (M : ℕ → ℝ) (u : E) (f : ℕ → E → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (f i)
  deriv : ∀ i x, fderiv ℝ (f i) x u = f (i + 1) x
  supp : ∀ i x, 1 < ‖x‖ → f i x = 0
  bound : ∀ i x, |f i x| ≤ M i

/-- The amplitude after some integrations by parts. -/
noncomputable def amp (f : ℕ → E → ℝ) (Q : E →L[ℝ] E) (u : E) (β : ℝ) (i k : ℕ) (x : E) : ℝ :=
  f i x * ((lin Q u β x)⁻¹) ^ k

section chain
variable {M : ℕ → ℝ} {u : E} {f : ℕ → E → ℝ} {Q : E →L[ℝ] E} {β : ℝ}

lemma amp_eq_zero (hf : Chain M u f) (i k : ℕ) {x : E} (hx : 1 < ‖x‖) : amp f Q u β i k x = 0 := by
  simp [amp, hf.supp i x hx]

lemma amp_hasCompactSupport (hf : Chain M u f) (i k : ℕ) :
    HasCompactSupport (amp f Q u β i k) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun x hx =>
    amp_eq_zero hf i k (by simpa using hx)

lemma amp_eventually (hf : Chain M u f) (i k : ℕ) {x : E} (hx : 1 < ‖x‖) :
    amp f Q u β i k =ᶠ[nhds x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact amp_eq_zero hf i k hy

lemma lin_contDiff : ContDiff ℝ 1 (lin Q u β) := by
  unfold lin
  exact contDiff_const.add ((contDiff_const.mul (Q.contDiff.inner ℝ contDiff_const)).div_const _)

lemma amp_contDiff (hf : Chain M u f) (hβ : 0 < β) (hu : ‖u‖ = 1) (hQ : ‖Q‖ ≤ β / 8) (i k : ℕ) :
    ContDiff ℝ 1 (amp f Q u β i k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge 1 ‖x‖ with hx | hx
  · exact contDiffAt_const.congr_of_eventuallyEq (amp_eventually hf i k hx)
  · have h := lin_ge hβ hu hQ (x := x) (by linarith)
    exact (hf.smooth i).contDiffAt.mul ((lin_contDiff.contDiffAt.inv (by linarith)).pow k)

lemma amp_fderiv (hf : Chain M u f) (hβ : 0 < β) (hu : ‖u‖ = 1) (hQ : ‖Q‖ ≤ β / 8) (i k : ℕ)
    (x : E) : fderiv ℝ (amp f Q u β i k) x u =
      amp f Q u β (i + 1) k x - k * (2 * ⟪Q u, u⟫ / β) * amp f Q u β i (k + 1) x := by
  rcases lt_or_ge 1 ‖x‖ with hx | hx
  · rw [(amp_eventually hf i k hx).fderiv_eq, amp_eq_zero hf _ _ hx, amp_eq_zero hf _ _ hx]; simp
  · have h := lin_ge hβ hu hQ (x := x) (by linarith)
    have h0 : lin Q u β x ≠ 0 := by linarith
    have hl : HasFDerivAt (lin Q u β) ((2 / β) • ((innerSL ℝ u).comp Q)) x := by
      have : lin Q u β = fun x => 1 + ((2 / β) • ((innerSL ℝ u).comp Q)) x := by
        ext y; simp [lin, real_inner_comm]; ring
      rw [this]
      exact (ContinuousLinearMap.hasFDerivAt _).const_add 1
    have h1 := (((hf.smooth i).differentiable one_ne_zero) x).hasFDerivAt.mul
      (((hasDerivAt_inv h0).comp_hasFDerivAt x hl).pow k)
    have h2 : fderiv ℝ (amp f Q u β i k) x = _ := h1.fderiv
    rw [h2]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      hf.deriv, amp, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm u (Q u)]
    rcases k with _ | k
    · simp
    · simp; field_simp; ring

lemma amp_bound (hf : Chain M u f) (hβ : 0 < β) (hu : ‖u‖ = 1) (hQ : ‖Q‖ ≤ β / 8) (i k : ℕ)
    (x : E) : |amp f Q u β i k x| ≤ (closedBall (0 : E) 1).indicator (fun _ => M i * 2 ^ k) x := by
  rcases lt_or_ge 1 ‖x‖ with hx | hx
  · rw [amp_eq_zero hf _ _ hx, indicator_of_notMem (by simpa using hx)]; simp
  · rw [indicator_of_mem (by simpa using hx)]
    have h := lin_ge hβ hu hQ (x := x) (by linarith)
    rw [amp, abs_mul, abs_pow, abs_inv, abs_of_pos (by linarith : 0 < lin Q u β x)]
    have : (lin Q u β x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hM : 0 ≤ M i := (abs_nonneg _).trans (hf.bound i x)
    have := inv_nonneg.2 (by linarith : 0 ≤ lin Q u β x)
    gcongr
    exact hf.bound i x

/-- The oscillatory integral of the amplitude. -/
noncomputable def oi (f : ℕ → E → ℝ) (Q : E →L[ℝ] E) (u b : E) (β : ℝ) (i k : ℕ) : ℂ :=
  ∫ x, (amp f Q u β i k x : ℂ) * e (-ph b Q x)

lemma oi_bound (hf : Chain M u f) (hβ : 0 < β) (hu : ‖u‖ = 1) (hQ : ‖Q‖ ≤ β / 8) (b : E)
    (i k : ℕ) : ‖oi f Q u b β i k‖ ≤ (volume (closedBall (0 : E) 1)).toReal * (M i * 2 ^ k) := by
  have : ∫ x, (closedBall (0 : E) 1).indicator (fun _ => M i * 2 ^ k) x =
      (volume (closedBall (0 : E) 1)).toReal * (M i * 2 ^ k) := by
    rw [integral_indicator measurableSet_closedBall]; simp [Measure.real]
  rw [← this]
  refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x => ?_)
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  · simpa using amp_bound hf hβ hu hQ i k x

lemma oi_step (hf : Chain M u f) (hu : ‖u‖ = 1) {b : E} (hb : b = β • u) (hβ : 0 < β)
    (hQ : ‖Q‖ ≤ β / 8) (hs : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (i k : ℕ) :
    2 * Real.pi * Complex.I * β * oi f Q u b β i k =
      oi f Q u b β (i + 1) (k + 1) -
        ((k + 1 : ℕ) * (2 * ⟪Q u, u⟫ / β) : ℝ) * oi f Q u b β i (k + 2) := by
  have hc := fun i k => (amp_contDiff hf hβ hu hQ i k)
  have hcc := fun i k => Complex.continuous_ofReal.comp (hc i k).continuous
  have hint : ∀ i k, Integrable (fun x => (amp f Q u β i k x : ℂ) * e (-ph b Q x)) := fun i k =>
    ((hcc i k).mul (by fun_prop)).integrable_of_hasCompactSupport
      (((amp_hasCompactSupport hf i k).comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).mul_right)
  have hw : ContDiff ℝ 1 (fun x => e (-ph b Q x)) :=
    contDiff_e.comp (contDiff_ph b Q).neg
  have hdw : ∀ x, fderiv ℝ (fun x => e (-ph b Q x)) x u =
      -(2 * Real.pi * Complex.I * β) * (lin Q u β x * e (-ph b Q x)) := by
    intro x
    have h1 : HasFDerivAt (fun x => -ph b Q x) (-fderiv ℝ (ph b Q) x) x :=
      (((contDiff_ph b Q (n := 1)).differentiable one_ne_zero) x).hasFDerivAt.neg
    have h2 := (hasDerivAt_e (-ph b Q x)).hasFDerivAt.comp x h1
    have h3 : fderiv ℝ (fun x => e (-ph b Q x)) x = _ := h2.fderiv
    rw [h3]
    have h4 : ⟪b, u⟫ = β := by rw [hb, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
    have h5 : (β : ℂ) * (lin Q u β x : ℂ) = (β + 2 * ⟪Q x, u⟫ : ℝ) := by
      rw [← Complex.ofReal_mul]; congr 1; unfold lin; field_simp
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_neg, Pi.neg_apply, fderiv_ph b Q hs, h4,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]
    rw [show -(2 * Real.pi * Complex.I * β) * ((lin Q u β x : ℂ) * e (-ph b Q x)) =
      -(2 * Real.pi * Complex.I) * ((β : ℂ) * (lin Q u β x : ℂ)) * e (-ph b Q x) by ring, h5]
    push_cast; ring
  have hda : ∀ x, fderiv ℝ (fun x => (amp f Q u β i (k + 1) x : ℂ)) x u =
      ((amp f Q u β (i + 1) (k + 1) x -
        (k + 1 : ℕ) * (2 * ⟪Q u, u⟫ / β) * amp f Q u β i (k + 2) x : ℝ) : ℂ) := by
    intro x
    rw [← amp_fderiv hf hβ hu hQ]
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hc i (k + 1)).differentiable one_ne_zero x).hasFDerivAt
    have h2 : fderiv ℝ (fun x => (amp f Q u β i (k + 1) x : ℂ)) x = _ := h1.fderiv
    rw [h2]; simp
  have hl : ∀ x, (amp f Q u β i (k + 1) x : ℂ) * lin Q u β x = amp f Q u β i k x := by
    intro x
    rcases lt_or_ge 1 ‖x‖ with hx | hx
    · rw [amp_eq_zero hf _ _ hx, amp_eq_zero hf _ _ hx]; simp
    · have h := lin_ge hβ hu hQ (x := x) (by linarith)
      rw [← Complex.ofReal_mul]; congr 1; unfold amp; rw [pow_succ]
      field_simp
  have e1 : ∀ x, (amp f Q u β i (k + 1) x : ℂ) * fderiv ℝ (fun x => e (-ph b Q x)) x u =
      -(2 * Real.pi * Complex.I * β) * ((amp f Q u β i k x : ℂ) * e (-ph b Q x)) := by
    intro x; rw [hdw, ← hl]; ring
  have e2 : ∀ x, fderiv ℝ (fun x => (amp f Q u β i (k + 1) x : ℂ)) x u * e (-ph b Q x) =
      (amp f Q u β (i + 1) (k + 1) x : ℂ) * e (-ph b Q x) -
        ((k + 1 : ℕ) * (2 * ⟪Q u, u⟫ / β) : ℝ) *
          ((amp f Q u β i (k + 2) x : ℂ) * e (-ph b Q x)) := by
    intro x; rw [hda]; push_cast; ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume) (v := u)
    (f := fun x => (amp f Q u β i (k + 1) x : ℂ)) (g := fun x => e (-ph b Q x))
    (by simp_rw [e2]; exact (hint _ _).sub ((hint _ _).const_mul _))
    (by simp_rw [e1]; exact (hint _ _).const_mul _) (hint _ _)
    (fun x _ => (Complex.ofRealCLM.contDiff.comp (hc i (k + 1))).differentiable one_ne_zero x)
    (fun x _ => hw.differentiable one_ne_zero x)
  simp_rw [e1, e2] at key
  rw [integral_const_mul, integral_sub (hint _ _) ((hint _ _).const_mul _),
    integral_const_mul] at key
  unfold oi
  linear_combination -key

end chain

lemma oi_decay (M : ℕ → ℝ) (N : ℕ) : ∀ i k, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E) (f : ℕ → E → ℝ)
    (Q : E →L[ℝ] E) (β : ℝ) (b : E), Chain M u f → ‖u‖ = 1 → b = β • u → 0 < β → ‖Q‖ ≤ β / 8 →
    (∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) → β ^ N * ‖oi f Q u b β i k‖ ≤ C := by
  induction N with
  | zero =>
    intro i k
    refine ⟨|(volume (closedBall (0 : E) 1)).toReal * (M i * 2 ^ k)|, abs_nonneg _,
      fun u f Q β b hf hu hb hβ hQ hs => ?_⟩
    simpa using (oi_bound hf hβ hu hQ b i k).trans (le_abs_self _)
  | succ N ih =>
    intro i k
    obtain ⟨C1, h1, H1⟩ := ih (i + 1) (k + 1)
    obtain ⟨C2, h2, H2⟩ := ih i (k + 2)
    refine ⟨C1 + (k + 1) * C2, by positivity, fun u f Q β b hf hu hb hβ hQ hs => ?_⟩
    have a1 := H1 u f Q β b hf hu hb hβ hQ hs
    have a2 := H2 u f Q β b hf hu hb hβ hQ hs
    have st := congrArg norm (oi_step hf hu hb hβ hQ hs i k)
    have hk : |2 * ⟪Q u, u⟫ / β| ≤ 1 := by
      have : |⟪Q u, u⟫| ≤ β / 8 := by
        calc _ ≤ ‖Q u‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖Q‖ * ‖u‖) * ‖u‖ := by gcongr; exact Q.le_opNorm u
          _ ≤ _ := by rw [hu]; simpa using hQ
      rw [abs_div, abs_mul, abs_of_pos hβ, div_le_one hβ]; norm_num; linarith
    have hr : ‖oi f Q u b β (i + 1) (k + 1) -
        ((k + 1 : ℕ) * (2 * ⟪Q u, u⟫ / β) : ℝ) * oi f Q u b β i (k + 2)‖ ≤
        ‖oi f Q u b β (i + 1) (k + 1)‖ + (k + 1) * ‖oi f Q u b β i (k + 2)‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      gcongr
      calc _ ≤ |((k + 1 : ℕ) : ℝ)| * 1 := by gcongr
        _ = _ := by push_cast; rw [mul_one, abs_of_pos (by positivity)]
    have hl : β * ‖oi f Q u b β i k‖ ≤ ‖2 * Real.pi * Complex.I * β * oi f Q u b β i k‖ := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ, abs_of_pos Real.pi_pos]
      have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      simp only [Complex.norm_ofNat, mul_one]
      gcongr
      nlinarith
    calc β ^ (N + 1) * ‖oi f Q u b β i k‖ = β ^ N * (β * ‖oi f Q u b β i k‖) := by ring
      _ ≤ β ^ N * (‖oi f Q u b β (i + 1) (k + 1)‖ + (k + 1) * ‖oi f Q u b β i (k + 2)‖) := by
        gcongr; exact hl.trans (st.le.trans hr)
      _ = β ^ N * ‖oi f Q u b β (i + 1) (k + 1)‖ +
          (k + 1) * (β ^ N * ‖oi f Q u b β i (k + 2)‖) := by ring
      _ ≤ _ := by gcongr

/-- Smooth functions supported in the unit ball with prescribed derivative bounds. -/
structure Amp (M : ℕ → ℝ) (g : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  supp : ∀ x, 1 < ‖x‖ → g x = 0
  bound : ∀ i x, ‖iteratedFDeriv ℝ i g x‖ ≤ M i

lemma Amp.chain {M : ℕ → ℝ} {g : E → ℝ} (hg : Amp M g) {u : E} (hu : ‖u‖ = 1) :
    Chain M u (fun i x => iteratedFDeriv ℝ i g x (fun _ => u)) where
  smooth i := by
    have : ContDiff ℝ 1 (iteratedFDeriv ℝ i g) :=
      hg.smooth.iteratedFDeriv_right (by exact_mod_cast le_top)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) ℝ (fun _ => u)).contDiff.comp this
  deriv i x := by
    have h : DifferentiableAt ℝ (iteratedFDeriv ℝ i g) x :=
      (hg.smooth.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) x
    have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) ℝ
      (fun _ => u)).hasFDerivAt.comp x h.hasFDerivAt
    have h2 : fderiv ℝ (fun x => iteratedFDeriv ℝ i g x (fun _ => u)) x = _ := h1.fderiv
    rw [h2, iteratedFDeriv_succ_apply_left]
    rfl
  supp i x hx := by
    have : g =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hg.supp y hy
    rw [(this.iteratedFDeriv ℝ i).eq_of_nhds]
    rcases i with _ | i
    · simp
    · rw [iteratedFDeriv_const_of_ne (by simp)]; simp
  bound i x := by
    refine ((iteratedFDeriv ℝ i g x).le_opNorm _).trans ?_
    simpa [hu] using hg.bound i x

/-- Non-stationary phase: rapid decay, uniformly over amplitudes and small quadratic parts. -/
theorem nonstationary (M : ℕ → ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E → ℝ) (b : E)
    (Q : E →L[ℝ] E), Amp M g → (∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) → ‖Q‖ ≤ ‖b‖ / 8 →
    ‖b‖ ^ N * ‖∫ x, (g x : ℂ) * e (-ph b Q x)‖ ≤ C := by
  obtain ⟨C, hC, H⟩ := oi_decay (E := E) M N 0 0
  obtain ⟨C', hC', H'⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E → ℝ) (b : E) (Q : E →L[ℝ] E), Amp M g →
      ‖∫ x, (g x : ℂ) * e (-ph b Q x)‖ ≤ C := by
    refine ⟨|∫ x, (closedBall (0 : E) 1).indicator (fun _ => M 0) x|, abs_nonneg _,
      fun g b Q hg => ?_⟩
    refine (norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x => ?_)).trans (le_abs_self _)
    · rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
    · rcases lt_or_ge 1 ‖x‖ with hx | hx
      · rw [hg.supp x hx, indicator_of_notMem (by simpa using hx)]; simp
      · rw [indicator_of_mem (by simpa using hx)]
        simpa using hg.bound 0 x
  refine ⟨C + C', by positivity, fun g b Q hg hs hQ => ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · have := H' g 0 Q hg
    calc _ ≤ 1 * ‖∫ x, (g x : ℂ) * e (-ph 0 Q x)‖ := by
          gcongr; simpa using pow_le_one₀ (n := N) le_rfl zero_le_one
      _ ≤ _ := by linarith
  · have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
    have hu : ‖(‖b‖⁻¹ • b)‖ = 1 := by rw [norm_smul]; simp [hb'.ne']
    have := H (‖b‖⁻¹ • b) _ Q ‖b‖ b (hg.chain hu) hu (by simp [smul_smul, hb'.ne']) hb' hQ hs
    simp only [oi, amp, iteratedFDeriv_zero_apply, pow_zero, mul_one] at this
    linarith

end FourierSpectrum
