module

public import FourierSpectrum.Decay
public import FourierSpectrum.Upper

/-!
# The lower bound near the first reference normal
-/

@[expose] public section

open MeasureTheory Module Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FourierSpectrum

variable {m : ℕ}

/-- The first reference normal, dual to `|x|² + |y|²`. -/
noncomputable def np : Amb m := am 0 (√2 / 2) (√2 / 2) 0

/-- A smooth bump on the parameter space. -/
noncomputable def bump (m : ℕ) : ContDiffBump (0 : Par m) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
/-- The smooth probability density on the parameter space. -/
noncomputable def dens (m : ℕ) : Par m → ℝ := (bump m).normed volume

lemma dens_nonneg (X : Par m) : 0 ≤ dens m X := (bump m).nonneg_normed X
lemma dens_cont : Continuous (dens m) := (bump m).continuous_normed
lemma dens_zero {X : Par m} (h : 1 < ‖X‖) : dens m X = 0 := by
  have : X ∉ Function.support (dens m) := by
    unfold dens
    rw [(bump m).support_normed_eq]
    simp only [mem_ball, dist_zero_right, not_lt]
    exact h.le
  simpa using this

lemma exists_amp (m : ℕ) : ∃ M : ℕ → ℝ, Amp M (dens m) := by
  have hs : ContDiff ℝ ∞ (dens m) := (bump m).contDiff_normed
  have hc : HasCompactSupport (dens m) := (bump m).hasCompactSupport_normed
  have h : ∀ i : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (dens m) x‖ ≤ C := fun i =>
    (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose M hM using h
  exact ⟨M, hs, fun x hx => dens_zero hx, hM⟩

/-- The probability measure on the parameter space. -/
noncomputable def muP (m : ℕ) : Measure (Par m) :=
  volume.withDensity fun X => ((dens m X).toNNReal : ℝ≥0∞)

instance : IsProbabilityMeasure (muP m) := by
  constructor
  rw [muP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have := ofReal_integral_eq_lintegral_ofReal (bump m).integrable_normed
    (ae_of_all volume fun X => dens_nonneg X)
  have h2 : ∫ X, dens m X = 1 := (bump m).integral_normed
  rw [show (∫ X, (bump m).normed volume X) = 1 from h2] at this
  rw [ENNReal.ofReal_one] at this
  exact this.symm

lemma muP_ball : muP m (closedBall 0 1)ᶜ = 0 := by
  rw [muP, withDensity_apply _ measurableSet_closedBall.compl,
    setLIntegral_congr_fun (g := fun _ => 0) measurableSet_closedBall.compl]
  · simp
  · intro X hX
    have : 1 < ‖X‖ := by simpa using hX
    simp [dens_zero this]

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

/-- The probability measure on the surface. -/
noncomputable def mu (L : Amb m ≃ₗᵢ[ℝ] D) : Measure D := (muP m).map fun X => L (surf X)

lemma param_cont (L : Amb m ≃ₗᵢ[ℝ] D) : Continuous fun X => L (surf X) :=
  L.continuous.comp surf_continuous

instance (L : Amb m ≃ₗᵢ[ℝ] D) : IsProbabilityMeasure (mu L) :=
  (Measure.isProbabilityMeasure_map_iff (param_cont L).aemeasurable).2 inferInstance

lemma mu_piece (L : Amb m ≃ₗᵢ[ℝ] D) : mu L (piece L)ᶜ = 0 := by
  rw [mu, Measure.map_apply (param_cont L).measurable (piece_compact L).measurableSet.compl]
  refine measure_mono_null (fun X hX => ?_) muP_ball
  intro h
  exact hX ⟨X, h, rfl⟩

lemma ft_mu (L : Amb m ≃ₗᵢ[ℝ] D) (v : D) (z : (ℝ ∙ v)ᗮ) :
    ft ((mu L).map (proj v)) z = ∫ X, (dens m X : ℂ) * e (-ph (L.symm z).fst
      (qop ((L.symm z).snd 0) ((L.symm z).snd 1) ((L.symm z).snd 2)) X) := by
  rw [ft_eq, integral_map (proj_continuous v).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mu,
    integral_map (param_cont L).aemeasurable (Continuous.aestronglyMeasurable (by
      have := proj_continuous v; fun_prop)), muP,
    integral_withDensity_eq_integral_smul dens_cont.measurable.real_toNNReal]
  congr 1; ext X
  rw [inner_proj, ← inner_surf, ← L.inner_map_map (L.symm z), L.apply_symm_apply, NNReal.smul_def,
    Real.coe_toNNReal _ (dens_nonneg X), Complex.real_smul]

lemma finrank_par : finrank ℝ (Par m) = 2 * m := by
  rw [(WithLp.linearEquiv 2 ℝ (Y m × Y m)).finrank_eq, finrank_prod]
  simp [two_mul]

/-- The projected measure decays at the optimal rate for normals close to `np`. -/
theorem decay (L : Amb m ≃ₗᵢ[ℝ] D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : D, ‖L.symm v - np‖ ≤ 1 / 100 →
    ∀ z : (ℝ ∙ v)ᗮ, ‖z‖ ^ m * ‖ft ((mu L).map (proj v)) z‖ ≤ C := by
  obtain ⟨M, hM⟩ := exists_amp m
  obtain ⟨C1, hC1, H1⟩ := nonstationary (E := Par m) M m
  obtain ⟨C2, hC2, H2⟩ := stationary hM
  refine ⟨2 ^ m * C1 + 90 ^ m * √C2, by positivity, fun v hv z => ?_⟩
  rw [ft_mu]
  set u := L.symm (z : D) with hu
  set p := u.snd 0
  set r := u.snd 1
  set q := u.snd 2
  set J := ‖∫ X, (dens m X : ℂ) * e (-ph u.fst (qop p r q) X)‖
  have hJ : 0 ≤ J := norm_nonneg _
  obtain ⟨s, hs⟩ : ∃ s, s = |p| + |r| + |q| := ⟨_, rfl⟩
  have hzu : ‖z‖ ≤ ‖u.fst‖ + s := by
    have : ‖z‖ = ‖u‖ := by rw [hu, L.symm.norm_map]; rfl
    rw [this, hs]; exact amb_le u
  rcases le_or_gt s (‖u.fst‖ / 8) with h | h
  · have h1 := H1 _ u.fst _ hM (qop_symm p r q) ((qop_norm_le p r q).trans (hs ▸ h))
    calc ‖z‖ ^ m * J ≤ (2 * ‖u.fst‖) ^ m * J := by
          gcongr; linarith [norm_nonneg u.fst]
      _ = 2 ^ m * (‖u.fst‖ ^ m * J) := by ring
      _ ≤ 2 ^ m * C1 := by gcongr
      _ ≤ _ := by have : 0 ≤ 90 ^ m * √C2 := by positivity
                  linarith
  · have hs0 : 0 < s := lt_of_le_of_lt (by positivity) h
    set w := L.symm v with hw
    have hort : ⟪u, w⟫ = 0 := by
      rw [hu, hw, L.symm.inner_map_map]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 z.2
    have hpr : |p + r| ≤ 13 / 100 * s := by
      have e1 : √2 / 2 * (p + r) = -⟪u, w - np⟫ := by
        rw [inner_sub_right, hort, inner_amb]
        simp [np]; ring
      have e2 : |⟪u, w - np⟫| ≤ 9 / 100 * s := by
        have k1 := (abs_real_inner_le_norm u (w - np))
        have k2 : ‖u‖ ≤ ‖u.fst‖ + s := by rw [hs]; exact amb_le u
        have : ‖u‖ * ‖w - np‖ ≤ (9 * s) * (1 / 100) := by
          gcongr; linarith
        linarith
      rw [← abs_neg, ← e1, abs_mul, abs_of_pos (by positivity)] at e2
      have e3 : (7 / 10 : ℝ) ≤ √2 / 2 := by
        have : (14 / 10 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith
      nlinarith [abs_nonneg (p + r)]
    have h2 := H2 u.fst (qop p r q) (s / 10) (qop_symm p r q) (by positivity) (qop_ge hs hpr)
    rw [finrank_par, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm 2 m, pow_mul,
      ← mul_pow] at h2
    have h3 : J * (s / 10) ^ m ≤ √C2 := Real.le_sqrt_of_sq_le h2
    calc ‖z‖ ^ m * J ≤ (90 * (s / 10)) ^ m * J := by gcongr; linarith
      _ = 90 ^ m * (J * (s / 10) ^ m) := by rw [mul_pow]; ring
      _ ≤ 90 ^ m * √C2 := by gcongr
      _ ≤ _ := by have : 0 ≤ 2 ^ m * C1 := by positivity
                  linarith

/-- Integrability of a function with one power near the origin and another one at infinity. -/
lemma integrable_two_powers {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {σ τ : ℝ}
    (hσ : -(finrank ℝ V : ℝ) < σ) (hτ : τ < -(finrank ℝ V : ℝ)) :
    Integrable (fun z : V => if ‖z‖ ≤ 1 then ‖z‖ ^ σ else ‖z‖ ^ τ) := by
  have hd : 0 < finrank ℝ V := finrank_pos
  rw [integrable_fun_norm_addHaar volume (f := fun y : ℝ => if y ≤ 1 then y ^ σ else y ^ τ),
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  have hc : ((finrank ℝ V - 1 : ℕ) : ℝ) = finrank ℝ V - 1 := by push_cast [Nat.cast_sub hd]; ring
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun y : ℝ => y ^ ((finrank ℝ V : ℝ) - 1 + σ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioc
    simp only [hy.2, if_true, smul_eq_mul]
    rw [Real.rpow_add hy.1, ← hc, Real.rpow_natCast]
  · have h : IntegrableOn (fun y : ℝ => y ^ ((finrank ℝ V : ℝ) - 1 + τ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy' : (1 : ℝ) < y := hy
    simp only [not_le.2 hy', if_false, smul_eq_mul]
    rw [Real.rpow_add (by linarith), ← hc, Real.rpow_natCast]

/-- Decay of order `m` gives spectrum at least `2m`. -/
theorem le_spectrum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (μ : Measure V)
    [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C) (h : ∀ z, ‖z‖ ^ m * ‖ft μ z‖ ≤ C) {θ : ℝ}
    (h0 : 0 ≤ θ) : ((2 * m : ℕ) : ℝ≥0∞) ≤ spectrum θ μ := by
  rcases h0.eq_or_lt with rfl | hθ
  · refine le_trans ?_ (le_iSup₂ (f := fun (s : ℝ≥0) (_ : energy s 0 μ < ⊤) => (s : ℝ≥0∞))
      ((2 * m : ℕ) : ℝ≥0) ?_)
    · simp
    · rw [energy, if_pos rfl]
      refine lt_of_le_of_lt (iSup_le fun z => ?_) (ENNReal.ofReal_lt_top (r := C ^ 2))
      rw [← ofReal_norm, ← ofReal_norm, NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖ft μ z‖ ^ 2 * ‖z‖ ^ (2 * m) = (‖z‖ ^ m * ‖ft μ z‖) ^ 2 := by ring
        _ ≤ _ := by gcongr; exact h z
  · refine le_of_forall_lt fun a ha => ?_
    obtain ⟨b, hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
    refine lt_of_lt_of_le hb1 ?_
    have hb0 : 0 < b := by
      have := lt_of_le_of_lt zero_le hb1
      exact_mod_cast this
    have hb2' : (b : ℝ) < 2 * m := by exact_mod_cast hb2
    refine le_iSup₂ (f := fun (s : ℝ≥0) (_ : energy s θ μ < ⊤) => (s : ℝ≥0∞)) b ?_
    rw [energy, if_neg hθ.ne']
    refine ENNReal.rpow_lt_top_of_nonneg hθ.le (ne_of_lt ?_)
    set σ : ℝ := (b : ℝ) / θ - finrank ℝ V with hσ
    have hbθ : 0 < (b : ℝ) / θ := by positivity
    have i1 := integrable_two_powers (V := V) (σ := σ) (τ := σ - m * (2 / θ)) (by rw [hσ]; linarith)
      (by
        have : (b : ℝ) / θ < m * (2 / θ) := by
          rw [div_lt_iff₀ hθ]; field_simp; linarith
        rw [hσ]; linarith)
    refine lt_of_le_of_lt (lintegral_mono_ae ?_)
      ((i1.const_mul (1 + C ^ (2 / θ))).lintegral_lt_top)
    have hne : ∀ᵐ z : V, z ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hp : 0 < 2 / θ := by positivity
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_pos hz0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCp : 0 ≤ C ^ (2 / θ) := by positivity
    split_ifs with hz1
    · have : ‖ft μ z‖ ^ (2 / θ) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (by simpa using norm_ft_le μ z) hp.le
      gcongr
      linarith
    · have h2 : ‖ft μ z‖ ≤ C * ‖z‖ ^ (-(m : ℝ)) := by
        rw [Real.rpow_neg hz0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
          mul_comm]
        exact h z
      calc _ ≤ (C * ‖z‖ ^ (-(m : ℝ))) ^ (2 / θ) * ‖z‖ ^ σ := by gcongr
        _ = C ^ (2 / θ) * ‖z‖ ^ (σ - m * (2 / θ)) := by
          rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hz0.le, mul_assoc,
            ← Real.rpow_add hz0]
          congr 2; ring
        _ ≤ _ := by gcongr; linarith

end FourierSpectrum
