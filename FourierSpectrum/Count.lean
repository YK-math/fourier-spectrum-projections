module

public import FourierSpectrum.Upper

/-!
# From averages to energies
-/

@[expose] public section

open MeasureTheory Module Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FourierSpectrum

variable {m : ℕ} {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

/-- The shell of frequencies used at scale `R`. -/
def shell {V : Type*} [NormedAddCommGroup V] (R : ℝ) : Set V := {z | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 41 * R}

section
variable {v : D} {P : Set (ℝ ∙ v)ᗮ} {q : Y m → (ℝ ∙ v)ᗮ} {n : ℕ} {c R₀ : ℝ}

/-- The set of parameters whose frequency is close to a given point is small. -/
lemma param_meas (hq : Family v P q n c (1 / 200) R₀) {R : ℝ} (hR : 1 ≤ R) (z : (ℝ ∙ v)ᗮ) :
    (volume.restrict (pbox m)) {p | ‖z + (R * p.1) • q p.2‖ ≤ 1 / 200} ≤
      ENNReal.ofReal (R⁻¹ ^ (m + 1)) * volume (closedBall (0 : Y m) 1) := by
  have hR0 : 0 < R := by linarith
  have hqc := hq.cont
  have hmeas : MeasurableSet {p : ℝ × Y m | ‖z + (R * p.1) • q p.2‖ ≤ 1 / 200} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [Measure.restrict_apply hmeas]
  rcases Set.eq_empty_or_nonempty
    ({p : ℝ × Y m | ‖z + (R * p.1) • q p.2‖ ≤ 1 / 200} ∩ pbox m) with h | ⟨p₀, h1, h2⟩
  · rw [h]; simp
  have hsub : {p : ℝ × Y m | ‖z + (R * p.1) • q p.2‖ ≤ 1 / 200} ∩ pbox m ⊆
      Icc (p₀.1 - R⁻¹ / 2) (p₀.1 + R⁻¹ / 2) ×ˢ closedBall p₀.2 R⁻¹ := by
    rintro p ⟨h3, h4⟩
    have hd : ‖(R * p.1) • q p.2 - (R * p₀.1) • q p₀.2‖ ≤ 1 / 100 := by
      have : (R * p.1) • q p.2 - (R * p₀.1) • q p₀.2 =
          (z + (R * p.1) • q p.2) - (z + (R * p₀.1) • q p₀.2) := by abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have a1 : ‖z + (R * p.1) • q p.2‖ ≤ 1 / 200 := h3
      have a2 : ‖z + (R * p₀.1) • q p₀.2‖ ≤ 1 / 200 := h1
      linarith
    have hp1 : 1 ≤ p.1 := h4.1.1
    have hRp : R ≤ R * p.1 := by nlinarith
    obtain ⟨b1, b2⟩ := hq.sep p.2 p₀.2 (by simpa using h4.2) (by simpa using h2.2) _ _ _
      (hR.trans hRp) hd
    rw [← mul_sub, abs_mul, abs_of_pos hR0] at b1
    have b3 : |p.1 - p₀.1| ≤ R⁻¹ / 2 := by
      rw [← one_div, div_div, le_div_iff₀ (by positivity)]; linarith
    have b4 : ‖p.2 - p₀.2‖ ≤ R⁻¹ := by
      rw [← one_div, le_div_iff₀ hR0]
      nlinarith [norm_nonneg (p.2 - p₀.2)]
    refine ⟨⟨by linarith [(abs_le.1 b3).1], by linarith [(abs_le.1 b3).2]⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm]; exact b4
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Measure.addHaar_closedBall volume p₀.2 (by positivity : 0 ≤ R⁻¹),
    ← Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [inv_pos.2 hR0])]
  gcongr
  rw [pow_succ']
  ring_nf
  exact le_rfl

/-- Averages over the frequency family are controlled by integrals over the shell. -/
lemma family_le (hq : Family v P q n c (1 / 200) R₀) {R : ℝ} (hR : 1 ≤ R)
    {G : (ℝ ∙ v)ᗮ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ζ in closedBall (0 : (ℝ ∙ v)ᗮ) (1 / 200), ∫⁻ p in pbox m, G (ζ - (R * p.1) • q p.2) ≤
      ENNReal.ofReal (R⁻¹ ^ (m + 1)) * volume (closedBall (0 : Y m) 1) *
        ∫⁻ z in shell R, G z := by
  have hqc := hq.cont
  haveI : IsFiniteMeasure (volume.restrict (pbox m)) :=
    ⟨by simpa using (pbox_compact m).measure_lt_top⟩
  have hSm : MeasurableSet (shell R : Set (ℝ ∙ v)ᗮ) :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have hTm : MeasurableSet {x : (ℝ × Y m) × (ℝ ∙ v)ᗮ | ‖x.2 + (R * x.1.1) • q x.1.2‖ ≤ 1 / 200} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [lintegral_lintegral_swap (by
    exact (hG.comp (by fun_prop : Measurable fun x : (ℝ ∙ v)ᗮ × (ℝ × Y m) =>
      x.1 - (R * x.2.1) • q x.2.2)).aemeasurable)]
  have h1 : ∀ p ∈ pbox m, ∫⁻ ζ in closedBall (0 : (ℝ ∙ v)ᗮ) (1 / 200), G (ζ - (R * p.1) • q p.2) =
      ∫⁻ z in shell R, ({x : (ℝ × Y m) × (ℝ ∙ v)ᗮ | ‖x.2 + (R * x.1.1) • q x.1.2‖ ≤ 1 / 200}.indicator
        (fun x => G x.2)) (p, z) := by
    intro p hp
    have ht : ‖p.2‖ ≤ 4 := by simpa using hp.2
    have hρ : p.1 ∈ Icc (1 : ℝ) 2 := hp.1
    rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_indicator hSm,
      ← lintegral_add_right_eq_self _ ((R * p.1) • q p.2)]
    congr 1; ext z
    by_cases hz : ‖z + (R * p.1) • q p.2‖ ≤ 1 / 200
    · have hzs : z ∈ (shell R : Set (ℝ ∙ v)ᗮ) := by
        have hw : ‖(R * p.1) • q p.2‖ = R * p.1 * ‖q p.2‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hρ.1])]
        have g1 := hq.ge _ ht
        have g2 := hq.le _ ht
        have l1 : R ≤ R * p.1 * ‖q p.2‖ := by
          have : R ≤ R * p.1 := by nlinarith [hρ.1]
          nlinarith
        have l2 : R * p.1 * ‖q p.2‖ ≤ R * 2 * 20 := by
          have := hρ.1; have := hρ.2
          gcongr
        have n1 := norm_sub_le (z + (R * p.1) • q p.2) z
        have n2 := norm_sub_le (z + (R * p.1) • q p.2) ((R * p.1) • q p.2)
        rw [add_sub_cancel_left, hw] at n1
        rw [add_sub_cancel_right, hw] at n2
        exact ⟨by linarith, by linarith⟩
      rw [indicator_of_mem (by simpa using hz), indicator_of_mem hzs,
        indicator_of_mem (by exact hz), add_sub_cancel_right]
    · rw [indicator_of_notMem (by simpa using hz)]
      by_cases hzs : z ∈ (shell R : Set (ℝ ∙ v)ᗮ)
      · rw [indicator_of_mem hzs, indicator_of_notMem (by exact hz)]
      · rw [indicator_of_notMem hzs]
  rw [setLIntegral_congr_fun (pbox_meas m) h1, lintegral_lintegral_swap (by
    exact ((hG.comp measurable_snd).indicator hTm).aemeasurable), ← lintegral_const_mul _ hG]
  refine lintegral_mono fun z => ?_
  have h2 : ∀ p : ℝ × Y m, ({x : (ℝ × Y m) × (ℝ ∙ v)ᗮ |
      ‖x.2 + (R * x.1.1) • q x.1.2‖ ≤ 1 / 200}.indicator (fun x => G x.2)) (p, z) =
      {p : ℝ × Y m | ‖z + (R * p.1) • q p.2‖ ≤ 1 / 200}.indicator (fun _ => G z) p := fun p => rfl
  simp_rw [h2]
  rw [lintegral_indicator_const (isClosed_le (by fun_prop) continuous_const).measurableSet, mul_comm]
  gcongr
  exact param_meas hq hR z

end

/-- Hölder's inequality on a finite measure space, for a lower bound on the first power. -/
lemma lintegral_pow_le {α : Type*} [MeasurableSpace α] (π : Measure α) {p : ℝ} (hp : 1 < p)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f π) :
    (∫⁻ x, f x ∂π) ^ p ≤ (∫⁻ x, f x ^ p ∂π) * π univ ^ (p - 1) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq π hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ x, f x ∂π) ^ p ≤ ((∫⁻ x, f x ^ p ∂π) ^ (1 / p) * π univ ^ (1 / p.conjExponent)) ^ p := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · rw [one_div, inv_mul_cancel₀ (by linarith), ENNReal.rpow_one]
        · rw [Real.conjExponent]; field_simp

lemma rpow_unbounded {a K R₀ : ℝ} (ha : 0 < a) (h : ∀ R ≥ R₀, R ^ a ≤ K) : False := by
  have h1 := (tendsto_rpow_atTop ha).eventually_gt_atTop K
  obtain ⟨R, h2, h3⟩ := (h1.and (eventually_ge_atTop R₀)).exists
  exact absurd (h R h3) (not_le.2 h2)

/-- The upper bound for the spectrum of an arbitrary measure on the projected surface. -/
theorem spectrum_le {n : ℕ} (hm : m = 2 * n) {v : D} (hv : v ≠ 0) (hD : finrank ℝ D = 2 * m + 3)
    {P : Set (ℝ ∙ v)ᗮ} {q : Y m → (ℝ ∙ v)ᗮ} {c R₀ : ℝ} (hc : 0 < c) (hR₀ : 1 ≤ R₀)
    (hq : Family v P q n c (1 / 200) R₀) (ν : Measure (ℝ ∙ v)ᗮ) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hP : ∀ᵐ y ∂ν, y ∈ P) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    spectrum θ ν ≤ ENNReal.ofReal (m + (m + 1) * θ) := by
  have hV : finrank ℝ (ℝ ∙ v)ᗮ = 2 * m + 2 := by
    haveI : Fact (finrank ℝ D = (2 * m + 2) + 1) := ⟨by omega⟩
    exact Submodule.finrank_orthogonal_span_singleton hv
  have hν0 : 0 < ν.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hν) (measure_ne_top _ _)
  set c₀ := c * ν.real univ with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hqc := hq.cont
  have hfc := ft_continuous ν
  have hbox : volume (pbox m) ≠ ⊤ := (pbox_compact m).measure_lt_top.ne
  refine iSup₂_le fun s hs => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  rw [not_le] at hlt
  rcases h0.eq_or_lt with rfl | hθ
  · -- the Fourier dimension
    simp only [mul_zero, add_zero] at hlt
    rw [energy, if_pos rfl] at hs
    set M := (⨆ z : (ℝ ∙ v)ᗮ, ‖ft ν z‖ₑ ^ (2 : ℝ) * ‖z‖ₑ ^ (s : ℝ)) with hM
    have hb : ∀ z : (ℝ ∙ v)ᗮ, ‖ft ν z‖ ^ (2 : ℝ) * ‖z‖ ^ (s : ℝ) ≤ M.toReal := by
      intro z
      have h2 := ENNReal.toReal_mono hs.ne
        (le_iSup (fun z : (ℝ ∙ v)ᗮ => ‖ft ν z‖ₑ ^ (2 : ℝ) * ‖z‖ₑ ^ (s : ℝ)) z)
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, toReal_enorm,
        toReal_enorm] at h2
    set B := (volume (pbox m)).toReal
    refine rpow_unbounded (a := (s : ℝ) - m) (K := (B / c₀) ^ 2 * M.toReal) (R₀ := R₀)
      (by linarith) fun R hR => ?_
    have hR1 : 1 ≤ R := hR₀.trans hR
    have hR0 : 0 < R := by linarith
    have hav := hq.avg ν inferInstance hP R hR 0 (by simp)
    have hz : ∀ p ∈ pbox m, ‖‖ft ν (0 - (R * p.1) • q p.2)‖‖ ≤ √(M.toReal * R ^ (-(s : ℝ))) := by
      intro p hp
      rw [norm_norm]
      refine Real.le_sqrt_of_sq_le ?_
      have hn : R ≤ ‖0 - (R * p.1) • q p.2‖ := by
        have h3 := hq.ge p.2 (by simpa using hp.2)
        have h4 : 1 ≤ p.1 := hp.1.1
        rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by nlinarith)]
        have : R ≤ R * p.1 := by nlinarith
        nlinarith
      have h5 := hb (0 - (R * p.1) • q p.2)
      rw [Real.rpow_two] at h5
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans ?_ h5
      gcongr
    have hle := (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
      (μ := volume) (s := pbox m) (pbox_compact m).measure_lt_top hz)
    have h6 := hav.trans hle
    rw [← hc₀, measureReal_def] at h6
    have h7 : (c₀ * (R ^ n)⁻¹) ^ 2 ≤ (M.toReal * R ^ (-(s : ℝ))) * B ^ 2 := by
      calc _ ≤ (√(M.toReal * R ^ (-(s : ℝ))) * B) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h8 : R ^ ((s : ℝ) - m) = R ^ (s : ℝ) * ((R ^ n)⁻¹) ^ 2 := by
      rw [Real.rpow_sub hR0, Real.rpow_natCast, hm, inv_pow, ← pow_mul, mul_comm n 2]; rfl
    rw [h8]
    have h9 : R ^ (s : ℝ) * R ^ (-(s : ℝ)) = 1 := by rw [← Real.rpow_add hR0]; simp
    have h10 : 0 < R ^ (s : ℝ) := by positivity
    have h11 : R ^ (s : ℝ) * (c₀ * (R ^ n)⁻¹) ^ 2 ≤ M.toReal * B ^ 2 := by
      calc _ ≤ R ^ (s : ℝ) * ((M.toReal * R ^ (-(s : ℝ))) * B ^ 2) := by gcongr
        _ = (R ^ (s : ℝ) * R ^ (-(s : ℝ))) * (M.toReal * B ^ 2) := by ring
        _ = _ := by rw [h9, one_mul]
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = R ^ (s : ℝ) * (c₀ * (R ^ n)⁻¹) ^ 2 := by ring
      _ ≤ _ := h11.trans (by rw [mul_comm])
  · -- positive `θ`
    rw [energy, if_neg hθ.ne'] at hs
    set σ : ℝ := (s : ℝ) / θ - finrank ℝ (ℝ ∙ v)ᗮ with hσ
    set p : ℝ := 2 / θ with hp
    have hp1 : 1 < p := by rw [hp, lt_div_iff₀ hθ]; linarith
    set I := ∫⁻ z : (ℝ ∙ v)ᗮ, ‖ft ν z‖ₑ ^ p * ‖z‖ₑ ^ σ with hI
    have hItop : I ≠ ⊤ := by
      intro h; rw [h, ENNReal.top_rpow_of_pos hθ] at hs; exact lt_irrefl _ hs
    set k : ℝ := min ((1 / 2 : ℝ) ^ σ) (41 ^ σ) with hk
    have hk0 : 0 < k := by positivity
    set U := volume (closedBall (0 : (ℝ ∙ v)ᗮ) (1 / 200)) with hU
    have hU0 : 0 < U.toReal := ENNReal.toReal_pos
      (measure_closedBall_pos _ _ (by norm_num)).ne' (isCompact_closedBall _ _).measure_lt_top.ne
    set A := volume (closedBall (0 : Y m) 1) with hA
    have hAt : A ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
    set M := volume (pbox m) ^ (p - 1) with hM
    have hMt : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hbox
    refine rpow_unbounded (a := ((s : ℝ) - (m + (m + 1) * θ)) / θ)
      (K := A.toReal * I.toReal * M.toReal / (U.toReal * c₀ ^ p * k)) (R₀ := R₀)
      (div_pos (by linarith) hθ) fun R hR => ?_
    have hR1 : 1 ≤ R := hR₀.trans hR
    have hR0 : 0 < R := by linarith
    have hGm : Measurable fun z : (ℝ ∙ v)ᗮ => ‖ft ν z‖ₑ ^ p := by
      have := hfc.measurable; fun_prop
    -- the weight on the shell
    have s1 : ENNReal.ofReal (k * R ^ σ) * ∫⁻ z in (shell R : Set (ℝ ∙ v)ᗮ), ‖ft ν z‖ₑ ^ p ≤ I := by
      rw [← lintegral_const_mul _ hGm]
      refine (setLIntegral_mono' ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).measurableSet fun z hz => ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [mul_comm]
      gcongr
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz.1
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz0]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total 0 σ with h | h
      · calc k * R ^ σ ≤ (1 / 2 : ℝ) ^ σ * R ^ σ := by gcongr; exact min_le_left _ _
          _ = (R / 2) ^ σ := by rw [← Real.mul_rpow (by norm_num) hR0.le]; congr 1; ring
          _ ≤ _ := Real.rpow_le_rpow (by positivity) hz.1 h
      · calc k * R ^ σ ≤ 41 ^ σ * R ^ σ := by gcongr; exact min_le_right _ _
          _ = (41 * R) ^ σ := by rw [← Real.mul_rpow (by norm_num) hR0.le]
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos hz0 hz.2 h
    -- the averages
    have s2 : ∀ ζ ∈ closedBall (0 : (ℝ ∙ v)ᗮ) (1 / 200), ENNReal.ofReal ((c₀ * (R ^ n)⁻¹) ^ p) ≤
        (∫⁻ x in pbox m, ‖ft ν (ζ - (R * x.1) • q x.2)‖ₑ ^ p) * M := by
      intro ζ hζ
      have hav := hq.avg ν inferInstance hP R hR ζ (by simpa using hζ)
      have hcc : Continuous fun x : ℝ × Y m => ft ν (ζ - (R * x.1) • q x.2) :=
        hfc.comp (by fun_prop)
      have h2 : ENNReal.ofReal (c₀ * (R ^ n)⁻¹) ≤
          ∫⁻ x in pbox m, ‖ft ν (ζ - (R * x.1) • q x.2)‖ₑ := by
        refine (ENNReal.ofReal_le_ofReal hav).trans ?_
        rw [ofReal_integral_norm_eq_lintegral_enorm
          (hcc.continuousOn.integrableOn_compact (pbox_compact m))]
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
      refine (ENNReal.rpow_le_rpow h2 (by linarith)).trans ?_
      have h3 := lintegral_pow_le (volume.restrict (pbox m)) hp1
        (hcc.measurable.enorm.aemeasurable)
      simpa using h3
    have s3 : ENNReal.ofReal ((c₀ * (R ^ n)⁻¹) ^ p) * U ≤
        ENNReal.ofReal (R⁻¹ ^ (m + 1)) * A * (∫⁻ z in (shell R : Set (ℝ ∙ v)ᗮ), ‖ft ν z‖ₑ ^ p) * M := by
      calc _ = ∫⁻ ζ in closedBall (0 : (ℝ ∙ v)ᗮ) (1 / 200),
            ENNReal.ofReal ((c₀ * (R ^ n)⁻¹) ^ p) := by simp [hU]
        _ ≤ ∫⁻ ζ in closedBall (0 : (ℝ ∙ v)ᗮ) (1 / 200),
            (∫⁻ x in pbox m, ‖ft ν (ζ - (R * x.1) • q x.2)‖ₑ ^ p) * M :=
          setLIntegral_mono' measurableSet_closedBall s2
        _ = (∫⁻ ζ in closedBall (0 : (ℝ ∙ v)ᗮ) (1 / 200),
            ∫⁻ x in pbox m, ‖ft ν (ζ - (R * x.1) • q x.2)‖ₑ ^ p) * M := lintegral_mul_const' _ _ hMt
        _ ≤ _ := by gcongr; exact family_le hq hR1 hGm
    have s4 : ENNReal.ofReal ((c₀ * (R ^ n)⁻¹) ^ p) * U * ENNReal.ofReal (k * R ^ σ) ≤
        ENNReal.ofReal (R⁻¹ ^ (m + 1)) * A * I * M := by
      calc _ ≤ (ENNReal.ofReal (R⁻¹ ^ (m + 1)) * A *
            (∫⁻ z in (shell R : Set (ℝ ∙ v)ᗮ), ‖ft ν z‖ₑ ^ p) * M) * ENNReal.ofReal (k * R ^ σ) := by
            gcongr
        _ = ENNReal.ofReal (R⁻¹ ^ (m + 1)) * A * (ENNReal.ofReal (k * R ^ σ) *
            ∫⁻ z in (shell R : Set (ℝ ∙ v)ᗮ), ‖ft ν z‖ₑ ^ p) * M := by ring
        _ ≤ _ := by gcongr
    have s5 := ENNReal.toReal_mono (by finiteness) s4
    simp only [ENNReal.toReal_mul] at s5
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at s5
    -- exponents
    have x1 : (c₀ * (R ^ n)⁻¹) ^ p = c₀ ^ p * R ^ (-(n * p)) := by
      rw [Real.mul_rpow hc₀0.le (by positivity), Real.rpow_neg hR0.le, Real.rpow_mul hR0.le,
        Real.rpow_natCast, Real.inv_rpow (by positivity)]
    have x2 : R⁻¹ ^ (m + 1) = R ^ (-((m : ℝ) + 1)) := by
      rw [Real.rpow_neg hR0.le, inv_pow]; norm_cast
    have x3 : R ^ (((s : ℝ) - (m + (m + 1) * θ)) / θ) * R ^ (-((m : ℝ) + 1)) =
        R ^ (-(n * p)) * R ^ σ := by
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
      congr 1
      rw [hσ, hV, hp, hm]; push_cast; field_simp; ring
    rw [x1, x2] at s5
    rw [le_div_iff₀ (by positivity)]
    have x4 : 0 < R ^ (-((m : ℝ) + 1)) := by positivity
    refine le_of_mul_le_mul_right ?_ x4
    calc _ = (R ^ (((s : ℝ) - (m + (m + 1) * θ)) / θ) * R ^ (-((m : ℝ) + 1))) *
          (U.toReal * c₀ ^ p * k) := by ring
      _ = c₀ ^ p * R ^ (-(n * p)) * U.toReal * (k * R ^ σ) := by rw [x3]; ring
      _ ≤ _ := s5.trans (le_of_eq (by ring))

end FourierSpectrum
