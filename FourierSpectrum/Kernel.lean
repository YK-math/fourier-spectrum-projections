module

public import FourierSpectrum.Osc

/-!
# The kernel obtained by averaging over the radial frequency
-/

@[expose] public section

open MeasureTheory Module Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff FourierTransform SchwartzMap

namespace FourierSpectrum

/-- A smooth bump supported in `[1, 2]`. -/
noncomputable def psi : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

lemma psi_eq_zero {ρ : ℝ} (h : ρ ∉ Icc (1 : ℝ) 2) : psi ρ = 0 := by
  apply psi.zero_of_le_dist
  rw [Real.dist_eq, show psi.rOut = 1 / 2 from rfl]
  by_contra h'
  rw [not_le, abs_lt] at h'
  exact h ⟨by linarith, by linarith⟩

lemma psi_cont : Continuous psi := psi.continuous
lemma psi_integrable : Integrable (fun ρ => (psi ρ : ℂ)) := psi.integrable.ofReal

/-- `ker τ = ∫ ψ(ρ) exp (2πi ρ τ) dρ`. -/
noncomputable def ker (τ : ℝ) : ℂ := ∫ ρ, (psi ρ : ℂ) * e (ρ * τ)

lemma exists_schwartz : ∃ f : 𝓢(ℝ, ℂ), ∀ τ, f τ = ker τ := by
  have h1 : HasCompactSupport (fun ρ => (psi ρ : ℂ)) :=
    psi.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have h2 : ContDiff ℝ ∞ (fun ρ => (psi ρ : ℂ)) := Complex.ofRealCLM.contDiff.comp psi.contDiff
  refine ⟨𝓕⁻ (h1.toSchwartzMap h2), fun τ => ?_⟩
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  unfold ker
  congr 1; ext ρ
  simp only [HasCompactSupport.toSchwartzMap_toFun, smul_eq_mul, e]
  rw [mul_comm]; congr 3
  simp [mul_comm]

lemma ker_bounds (N : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ Differentiable ℝ ker ∧
    (∀ τ, (1 + |τ|) ^ N * ‖ker τ‖ ≤ D) ∧ ∀ τ, (1 + |τ|) ^ N * ‖deriv ker τ‖ ≤ D := by
  obtain ⟨f, hf⟩ := exists_schwartz
  have hf' : ker = f := funext fun x => (hf x).symm
  refine ⟨2 ^ N * (Finset.Iic (N, 1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
    by positivity, ?_, fun τ => ?_, fun τ => ?_⟩
  · rw [hf']; exact f.differentiable
  · have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 1)) (k := N) (n := 0)
      le_rfl (by simp) f τ
    rw [hf']; simpa using this
  · have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 1)) (k := N) (n := 1)
      le_rfl (by simp) f τ
    rw [hf']
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at this
    simpa using this

lemma ker_continuous : Continuous ker := (ker_bounds 0).choose_spec.2.1.continuous

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

lemma weight_integrable {n : ℕ} (hn : finrank ℝ Y = 2 * n) :
    Integrable (fun s : Y => ((1 + ‖s‖ ^ 2) ^ (n + 1))⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Y) (μ := volume) (r := 2 * (n + 1))
    (by rw [hn]; push_cast; linarith)
  refine h.congr (ae_of_all _ fun s => ?_)
  simp only
  rw [show (-(2 * ((n : ℝ) + 1)) / 2) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma ker_sq_integrable {n : ℕ} (hn : finrank ℝ Y = 2 * n) :
    Integrable (fun s : Y => ker (‖s‖ ^ 2)) := by
  obtain ⟨D, hD, -, h1, -⟩ := ker_bounds (n + 1)
  refine ((weight_integrable hn).const_mul D).mono'
    (ker_continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  have := h1 (‖s‖ ^ 2)
  rw [abs_of_nonneg (by positivity)] at this
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact this

/-- The constant `∫ ker (|s|²) ds`. -/
noncomputable def kc (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] : ℂ := ∫ s : Y, ker (‖s‖ ^ 2)

lemma gauss_step {n : ℕ} (hn : finrank ℝ Y = 2 * n) {η : ℝ} (hη : 0 < η) :
    ∫ s : Y, (Real.exp (-η * ‖s‖ ^ 2) : ℂ) * ker (‖s‖ ^ 2) =
      ∫ ρ, (psi ρ : ℂ) * (Real.pi / (η - 2 * Real.pi * ρ * Complex.I)) ^ n := by
  have hg : Integrable (fun s : Y => (Real.exp (-η * ‖s‖ ^ 2) : ℂ)) := by
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Y) (b := (η : ℂ)) (by simpa using hη) 0 0)
    refine this.congr (ae_of_all _ fun s => ?_)
    simp
  have hF : Integrable (Function.uncurry fun (s : Y) (ρ : ℝ) =>
      (Real.exp (-η * ‖s‖ ^ 2) : ℂ) * ((psi ρ : ℂ) * e (ρ * ‖s‖ ^ 2))) (volume.prod volume) := by
    refine (hg.mul_prod psi_integrable).mono ?_ (ae_of_all _ fun x => ?_)
    · have := psi_cont
      exact Continuous.aestronglyMeasurable (by simp only [Function.uncurry_def]; fun_prop)
    · simp only [Function.uncurry_def, norm_mul, norm_e, mul_one]; rfl
  simp only [ker]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hF]
  congr 1; ext ρ
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Y) (b := η - 2 * Real.pi * ρ * Complex.I)
    (by simpa using hη)
  rw [hn] at h
  have h2 : ((2 * n : ℕ) : ℂ) / 2 = (n : ℕ) := by push_cast; ring
  rw [h2, Complex.cpow_natCast] at h
  rw [← h, ← integral_const_mul]
  congr 1; ext s
  rw [show (Real.exp (-η * ‖s‖ ^ 2) : ℂ) * ((psi ρ : ℂ) * e (ρ * ‖s‖ ^ 2)) =
    psi ρ * ((Real.exp (-η * ‖s‖ ^ 2) : ℂ) * e (ρ * ‖s‖ ^ 2)) by ring]
  congr 1
  rw [Complex.ofReal_exp, e, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma kc_eq {n : ℕ} (hn : finrank ℝ Y = 2 * n) :
    kc Y = ∫ ρ, (psi ρ : ℂ) * (Real.pi / (((0 : ℝ) : ℂ) - 2 * Real.pi * ρ * Complex.I)) ^ n := by
  have h1 : Tendsto (fun η : ℝ => ∫ s : Y, (Real.exp (-η * ‖s‖ ^ 2) : ℂ) * ker (‖s‖ ^ 2))
      (𝓝[>] 0) (𝓝 (kc Y)) := by
    unfold kc
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖ker (‖s‖ ^ 2)‖)
      (Eventually.of_forall fun η => ?_) ?_ (ker_sq_integrable hn).norm (ae_of_all _ fun s => ?_)
    · have := ker_continuous
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine ae_of_all _ fun s => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have : (0 : ℝ) < η := hη
      nlinarith [sq_nonneg ‖s‖]
    · have : ContinuousAt (fun η : ℝ => (Real.exp (-η * ‖s‖ ^ 2) : ℂ) * ker (‖s‖ ^ 2)) 0 := by
        fun_prop
      have h := this.tendsto
      simp only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
  have hden : ∀ (η ρ : ℝ), 1 ≤ ρ → 2 * Real.pi ≤ ‖(η : ℂ) - 2 * Real.pi * ρ * Complex.I‖ := by
    intro η ρ hρ
    have := Complex.abs_im_le_norm ((η : ℂ) - 2 * Real.pi * ρ * Complex.I)
    simp at this
    refine le_trans ?_ this
    rw [abs_of_pos (by linarith)]
    nlinarith [Real.pi_pos]
  have h2 : Tendsto (fun η : ℝ => ∫ ρ, (psi ρ : ℂ) *
      (Real.pi / ((η : ℂ) - 2 * Real.pi * ρ * Complex.I)) ^ n) (𝓝[>] 0)
      (𝓝 (∫ ρ, (psi ρ : ℂ) * (Real.pi / (((0 : ℝ) : ℂ) - 2 * Real.pi * ρ * Complex.I)) ^ n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ρ => ‖(psi ρ : ℂ)‖)
      (Eventually.of_forall fun η => ?_) (Eventually.of_forall fun η => ae_of_all _ fun ρ => ?_)
      psi_integrable.norm (ae_of_all _ fun ρ => ?_)
    · have := psi_cont.measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · by_cases hρ : ρ ∈ Icc (1 : ℝ) 2
      · rw [norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [norm_pow, norm_div]
        refine pow_le_one₀ (by positivity) ?_
        have := hden η ρ hρ.1
        rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        refine div_le_one_of_le₀ (by linarith [Real.pi_pos]) (norm_nonneg _)
      · simp [psi_eq_zero hρ]
    · by_cases hρ : ρ ∈ Icc (1 : ℝ) 2
      · have h0 : ((0 : ℝ) : ℂ) - 2 * Real.pi * ρ * Complex.I ≠ 0 := by
          rw [← norm_pos_iff]; linarith [hden 0 ρ hρ.1, Real.pi_pos]
        have : ContinuousAt (fun η : ℝ => (psi ρ : ℂ) *
            (Real.pi / ((η : ℂ) - 2 * Real.pi * ρ * Complex.I)) ^ n) 0 := by
          fun_prop (disch := exact h0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      · simp [psi_eq_zero hρ]
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact gauss_step hn hη

lemma kc_ne_zero {n : ℕ} (hn : finrank ℝ Y = 2 * n) : kc Y ≠ 0 := by
  have h : kc Y = ((∫ ρ, psi ρ * (1 / (2 * ρ)) ^ n : ℝ) : ℂ) * Complex.I ^ n := by
    rw [kc_eq hn, ← integral_complex_ofReal, ← integral_mul_const]
    congr 1; ext ρ
    by_cases hρ : ρ ∈ Icc (1 : ℝ) 2
    · have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hρ.1] : ρ ≠ 0)
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      rw [mul_assoc (psi ρ : ℂ), ← mul_pow]
      congr 2
      have := Complex.I_ne_zero
      rw [zero_sub, div_eq_iff (by simp [h0, hp])]
      field_simp
      simp
    · simp [psi_eq_zero hρ]
  rw [h]
  refine mul_ne_zero ?_ (pow_ne_zero _ Complex.I_ne_zero)
  have hm : ∀ ρ, 0 ≤ psi ρ * (1 / (2 * ρ)) ^ n := by
    intro ρ
    by_cases hρ : ρ ∈ Icc (1 : ℝ) 2
    · have := hρ.1
      have := psi.nonneg (x := ρ)
      positivity
    · simp [psi_eq_zero hρ]
  have hle : ∀ ρ, psi ρ * (1 / 4) ^ n ≤ psi ρ * (1 / (2 * ρ)) ^ n := by
    intro ρ
    by_cases hρ : ρ ∈ Icc (1 : ℝ) 2
    · have := hρ.1
      have := hρ.2
      have := psi.nonneg (x := ρ)
      gcongr
      linarith
    · simp [psi_eq_zero hρ]
  have hi : Integrable (fun ρ => psi ρ * (1 / (2 * ρ)) ^ n) := by
    refine psi.integrable.mono' ?_ (ae_of_all _ fun ρ => ?_)
    · have := psi_cont.measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (hm ρ)]
      by_cases hρ : ρ ∈ Icc (1 : ℝ) 2
      · refine mul_le_of_le_one_right psi.nonneg (pow_le_one₀ ?_ ?_)
        · have := hρ.1; positivity
        · rw [div_le_one (by linarith [hρ.1])]; linarith [hρ.1]
      · simp [psi_eq_zero hρ]
  have : 0 < ∫ ρ, psi ρ * (1 / (2 * ρ)) ^ n := by
    refine lt_of_lt_of_le ?_ (integral_mono (psi.integrable.mul_const _) hi hle)
    rw [integral_mul_const]
    exact mul_pos (psi.integral_pos (μ := volume)) (by positivity)
  exact_mod_cast this.ne'

/-- The averaged kernel is stable under small Lipschitz perturbations of the argument. -/
theorem kernel_perturb {n : ℕ} (hn : finrank ℝ Y = 2 * n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ R₀ ≥ 1, ∀ R ≥ R₀, ∀ (G : Y → Y) (t₀ : Y), Continuous G → ‖t₀‖ ≤ 3 →
      (∀ t, ‖G t - (t - t₀)‖ ≤ δ * ‖t - t₀‖) →
      ‖(∫ t in closedBall (0 : Y) 4, ker (R * ‖G t‖ ^ 2)) - ((R ^ n)⁻¹ : ℝ) * kc Y‖ ≤
        ε * (R ^ n)⁻¹ := by
  obtain ⟨D, hD, hdiff, hk0, hk1⟩ := ker_bounds (n + 2)
  set w : Y → ℝ := fun s => ((1 + ‖s‖ ^ 2) ^ (n + 1))⁻¹ with hw
  have hwi : Integrable w := weight_integrable hn
  set W := ∫ s, w s with hW
  have hW0 : 0 ≤ W := integral_nonneg fun s => by positivity
  set A := 12 * 4 ^ (n + 1) * D with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨min (1 / 2) (ε / (2 * (A * W + 1))), by positivity,
    max 1 (2 * (D * W + 1) / ε), le_max_left _ _, ?_⟩
  intro R hR G t₀ hG ht₀ hGt
  set δ := min (1 / 2) (ε / (2 * (A * W + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * (A * W) ≤ ε / 2 := by
    have : δ ≤ ε / (2 * (A * W + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [mul_nonneg hA0 hW0]
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : D * W * R⁻¹ ≤ ε / 2 := by
    have : 2 * (D * W + 1) / ε ≤ R := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hε] at this
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have hR0 : 0 < R := by linarith
  have hsc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Y → F),
      ∫ t, f (√R • (t - t₀)) = (R ^ n)⁻¹ • ∫ s, f s := by
    intro F _ _ f
    rw [integral_sub_right_eq_self (fun t => f (√R • t)) t₀,
      Measure.integral_comp_smul_of_nonneg volume f (√R) (hR := Real.sqrt_nonneg R), hn, pow_mul,
      Real.sq_sqrt hR0.le]
  have hsq : ∀ t, ‖√R • (t - t₀)‖ ^ 2 = R * ‖t - t₀‖ ^ 2 := by
    intro t
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg R), Real.sq_sqrt hR0.le]
  have hint : ∀ {F : Type} [NormedAddCommGroup F] (f : Y → F), Integrable f →
      Integrable (fun t => f (√R • (t - t₀))) := by
    intro F _ f hf
    exact (hf.comp_smul (by positivity)).comp_sub_right t₀
  set f0 : Y → ℂ := fun t => ker (‖√R • (t - t₀)‖ ^ 2) with hf0
  set f1 : Y → ℂ := fun t => ker (R * ‖G t‖ ^ 2) with hf1
  have hf0i : Integrable f0 := hint (fun s => ker (‖s‖ ^ 2)) (ker_sq_integrable hn)
  have hf0v : ∫ t, f0 t = ((R ^ n)⁻¹ : ℝ) * kc Y := by
    have := hsc (fun s => ker (‖s‖ ^ 2))
    rw [hf0, this, Complex.real_smul]; rfl
  have hwi' : Integrable (fun t => w (√R • (t - t₀))) := hint w hwi
  have hwv : ∫ t, w (√R • (t - t₀)) = (R ^ n)⁻¹ * W := hsc w
  have hdiffb : ∀ t, ‖f1 t - f0 t‖ ≤ δ * A * w (√R • (t - t₀)) := by
    intro t
    set b := R * ‖t - t₀‖ ^ 2 with hb
    have hb0 : 0 ≤ b := by positivity
    set a := R * ‖G t‖ ^ 2 with ha
    have h1 : ‖G t‖ ≤ (1 + δ) * ‖t - t₀‖ := by
      have := norm_sub_norm_le (G t) (t - t₀)
      linarith [hGt t]
    have h2 : (1 - δ) * ‖t - t₀‖ ≤ ‖G t‖ := by
      have := norm_sub_norm_le (t - t₀) (G t)
      rw [norm_sub_rev (t - t₀) (G t)] at this
      linarith [hGt t]
    have h3 : b / 4 ≤ a := by
      have : (‖t - t₀‖ / 2) ^ 2 ≤ ‖G t‖ ^ 2 := by
        gcongr
        nlinarith [norm_nonneg (t - t₀)]
      rw [ha, hb]; nlinarith
    have h4 : |a - b| ≤ 3 * δ * b := by
      have e1 : a - b = R * (‖G t‖ ^ 2 - ‖t - t₀‖ ^ 2) := by rw [ha, hb]; ring
      rw [e1, abs_mul, abs_of_pos hR0, hb]
      have : |‖G t‖ ^ 2 - ‖t - t₀‖ ^ 2| ≤ 3 * δ * ‖t - t₀‖ ^ 2 := by
        have hp1 : ‖G t‖ ^ 2 ≤ ((1 + δ) * ‖t - t₀‖) ^ 2 := by gcongr
        have hp2 : ((1 - δ) * ‖t - t₀‖) ^ 2 ≤ ‖G t‖ ^ 2 := by
          gcongr
          exact mul_nonneg (by linarith) (norm_nonneg _)
        have := sq_nonneg ‖t - t₀‖
        have hd2 : δ ^ 2 ≤ δ := by nlinarith
        rw [abs_le]; constructor <;> nlinarith
      calc _ ≤ R * (3 * δ * ‖t - t₀‖ ^ 2) := by gcongr
        _ = _ := by ring
    have h5 : ‖ker a - ker b‖ ≤ D * ((1 + b / 4) ^ (n + 2))⁻¹ * |a - b| := by
      have hconv : Convex ℝ (Ici (b / 4)) := convex_Ici _
      have := hconv.norm_image_sub_le_of_norm_deriv_le (f := ker) (𝕜 := ℝ)
        (C := D * ((1 + b / 4) ^ (n + 2))⁻¹) (x := b) (y := a)
        (fun x _ => hdiff x) (fun x hx => ?_) (by simp; linarith) h3
      · simpa using this
      · have hx' : b / 4 ≤ x := hx
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        refine le_trans ?_ (hk1 x)
        gcongr
        exact hx'.trans (le_abs_self x)
    have h6 : f1 t - f0 t = ker a - ker b := by simp only [hf1, hf0, hsq, ha, hb]
    rw [h6]
    refine h5.trans ?_
    simp only [hw, hsq]
    rw [← hb]
    calc D * ((1 + b / 4) ^ (n + 2))⁻¹ * |a - b| ≤ D * ((1 + b / 4) ^ (n + 2))⁻¹ * (3 * δ * b) := by
          gcongr
      _ ≤ D * ((1 + b / 4) ^ (n + 2))⁻¹ * (12 * δ * (1 + b / 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = 12 * δ * D * ((1 + b / 4) ^ (n + 1))⁻¹ := by
          rw [pow_succ _ (n + 1)]; field_simp
      _ ≤ 12 * δ * D * ((((1 + b) / 4) ^ (n + 1))⁻¹) := by
          have : (1 + b) / 4 ≤ 1 + b / 4 := by linarith
          gcongr
      _ = _ := by rw [div_pow, inv_div, hA]; ring
  have htail : ∀ t ∈ (closedBall (0 : Y) 4)ᶜ, ‖f0 t‖ ≤ D * R⁻¹ * w (√R • (t - t₀)) := by
    intro t ht
    have ht' : 4 < ‖t‖ := by simpa using ht
    have h1 : 1 ≤ ‖t - t₀‖ := by
      have := norm_sub_norm_le t t₀; linarith
    have h2 := hk0 (R * ‖t - t₀‖ ^ 2)
    rw [abs_of_nonneg (by positivity)] at h2
    simp only [hf0, hw, hsq]
    set b := R * ‖t - t₀‖ ^ 2 with hb
    have hbR : R ≤ 1 + b := by
      have : 1 ≤ ‖t - t₀‖ ^ 2 := one_le_pow₀ h1
      nlinarith
    have hb0 : 0 ≤ b := by positivity
    calc ‖ker b‖ ≤ D * ((1 + b) ^ (n + 2))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact h2
      _ = D * (1 + b)⁻¹ * ((1 + b) ^ (n + 1))⁻¹ := by rw [pow_succ _ (n + 1)]; field_simp
      _ ≤ _ := by gcongr
  have hf1c : Continuous f1 := ker_continuous.comp (by fun_prop)
  have hf1i : IntegrableOn f1 (closedBall (0 : Y) 4) :=
    hf1c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hsplit := integral_add_compl (μ := volume) (measurableSet_closedBall (x := (0 : Y)) (ε := 4))
    hf0i
  rw [← hf0v, ← hsplit, ← sub_sub, ← integral_sub hf1i hf0i.integrableOn]
  refine (norm_sub_le _ _).trans ?_
  have p1 : ‖∫ t in closedBall (0 : Y) 4, (f1 t - f0 t)‖ ≤ δ * A * ((R ^ n)⁻¹ * W) := by
    rw [← hwv, ← integral_const_mul]
    refine (norm_integral_le_of_norm_le (hwi'.const_mul _).integrableOn
      (ae_of_all _ hdiffb)).trans ?_
    exact setIntegral_le_integral (hwi'.const_mul _) (ae_of_all _ fun t => by simp only [hw]; positivity)
  have p2 : ‖∫ t in (closedBall (0 : Y) 4)ᶜ, f0 t‖ ≤ D * R⁻¹ * ((R ^ n)⁻¹ * W) := by
    rw [← hwv, ← integral_const_mul]
    refine (norm_integral_le_of_norm_le (hwi'.const_mul _).integrableOn
      ((ae_restrict_iff' measurableSet_closedBall.compl).2 (ae_of_all _ htail))).trans ?_
    exact setIntegral_le_integral (hwi'.const_mul _) (ae_of_all _ fun t => by simp only [hw]; positivity)
  have hRn : 0 ≤ (R ^ n)⁻¹ := by positivity
  calc _ ≤ (δ * (A * W) + D * W * R⁻¹) * (R ^ n)⁻¹ := by linarith
    _ ≤ (ε / 2 + ε / 2) * (R ^ n)⁻¹ := by gcongr
    _ = _ := by ring

end FourierSpectrum
