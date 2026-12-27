module

public import FourierSpectrum.Osc

/-!
# Decay for non-degenerate quadratic phases

The square of the oscillatory integral is written as a double integral; after the substitution
`X = Y + H` the phase is linear in `Y`, and the non-stationary estimate applies.
-/

@[expose] public section

open MeasureTheory Module Metric Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FourierSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Derivative bounds for the products `g (· + H) * g`. -/
noncomputable def prodBound (M : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M j * M (i - j)

lemma Amp.shift {M : ℕ → ℝ} {g : E → ℝ} (hg : Amp M g) (H : E) :
    Amp (prodBound M) (fun y => g (y + H) * g y) where
  smooth := (hg.smooth.comp (contDiff_id.add contDiff_const)).mul hg.smooth
  supp x hx := by simp [hg.supp x hx]
  bound i x := by
    refine (norm_iteratedFDeriv_mul_le (N := ∞)
      (hg.smooth.comp (contDiff_id.add contDiff_const)) hg.smooth x (by exact_mod_cast le_top)).trans
      (Finset.sum_le_sum fun j _ => ?_)
    have h : iteratedFDeriv ℝ j (g ∘ fun y => id y + H) x = iteratedFDeriv ℝ j g (x + H) :=
      iteratedFDeriv_comp_add_right j H x
    rw [h]
    have := (norm_nonneg _).trans (hg.bound j x)
    gcongr
    · exact hg.bound j _
    · exact hg.bound _ _

theorem stationary {M : ℕ → ℝ} {g : E → ℝ} (hg : Amp M g) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : E) (Q : E →L[ℝ] E) (κ : ℝ), (∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) → 0 < κ →
      (∀ x, κ * ‖x‖ ≤ ‖Q x‖) →
      ‖∫ x, (g x : ℂ) * e (-ph b Q x)‖ ^ 2 ≤ C * (κ ^ finrank ℝ E)⁻¹ := by
  set n := finrank ℝ E with hn
  obtain ⟨C0, hC0, H0⟩ := nonstationary (E := E) (prodBound M) 0
  obtain ⟨C1, hC1, H1⟩ := nonstationary (E := E) (prodBound M) (n + 1)
  have hw : Integrable (fun x : E => (1 + ‖x‖) ^ (-((n : ℝ) + 1))) :=
    integrable_one_add_norm (by rw [← hn]; linarith)
  refine ⟨2 ^ n * (C0 + C1) * ∫ x : E, (1 + ‖x‖) ^ (-((n : ℝ) + 1)), by positivity,
    fun b Q κ hs hκ hQ => ?_⟩
  set J := ∫ x, (g x : ℂ) * e (-ph b Q x) with hJ
  have hgc : Continuous g := hg.smooth.continuous
  let K : E → E → ℂ := fun y h => (g y : ℂ) * e (ph b Q y) * ((g (y + h) : ℂ) * e (-ph b Q (y + h)))
  have hKc : Continuous (Function.uncurry K) := by
    simp only [K, Function.uncurry_def]
    have := continuous_ph b Q
    fun_prop
  have hKs : HasCompactSupport (Function.uncurry K) := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : E) 2)) fun x hx => ?_
    simp only [Function.uncurry_def, K]
    by_cases h1 : 1 < ‖x.1‖
    · simp [hg.supp _ h1]
    · have h2 : 1 < ‖x.1 + x.2‖ := by
        have h3 : 2 < ‖x.2‖ := by
          by_contra h3
          exact hx ⟨by simpa using not_lt.1 h1, by simpa using not_lt.1 h3⟩
        have h4 : ‖x.2‖ ≤ ‖x.1 + x.2‖ + ‖x.1‖ := by
          simpa using norm_sub_le (x.1 + x.2) x.1
        linarith [not_lt.1 h1]
      simp [hg.supp _ h2]
  have hKi : Integrable (Function.uncurry K) ((volume : Measure E).prod volume) :=
    hKc.integrable_of_hasCompactSupport hKs
  have hsq : (‖J‖ ^ 2 : ℂ) = ∫ h, ∫ y, K y h := by
    rw [← integral_integral_swap hKi]
    have h1 : ∀ y, ∫ h, K y h = (g y : ℂ) * e (ph b Q y) * J := by
      intro y
      simp only [K]
      rw [integral_const_mul, integral_add_left_eq_self (fun x => (g x : ℂ) * e (-ph b Q x)) y]
    simp_rw [h1]
    rw [integral_mul_const, ← Complex.conj_mul']
    congr 1
    rw [hJ, ← integral_conj]
    congr 1; ext y
    rw [map_mul, conj_e, neg_neg, Complex.conj_ofReal]
  have hin : ∀ h, ‖∫ y, K y h‖ ≤ 2 ^ n * (C0 + C1) * (1 + ‖κ • h‖) ^ (-((n : ℝ) + 1)) := by
    intro h
    have h1 : ∀ y, K y h = ((fun y => g (y + h) * g y) y : ℂ) * e (-ph ((2 : ℝ) • Q h) 0 y) *
        e (-ph b Q h) := by
      intro y
      simp only [K]
      rw [show (g y : ℂ) * e (ph b Q y) * ((g (y + h) : ℂ) * e (-ph b Q (y + h))) =
        g (y + h) * g y * (e (ph b Q y) * e (-ph b Q (y + h))) by ring, ← e_add, mul_assoc
        (((fun y => g (y + h) * g y) y : ℂ)), ← e_add]
      congr 1
      · push_cast; ring
      congr 1
      simp only [ph, inner_add_left, inner_add_right, map_add, inner_smul_left]
      simp [hs y h, real_inner_comm (Q h) y]
      ring
    simp_rw [h1]
    rw [integral_mul_const, norm_mul, norm_e, mul_one]
    have a0 := H0 _ ((2 : ℝ) • Q h) 0 (hg.shift h) (by simp) (by simp; positivity)
    have a1 := H1 _ ((2 : ℝ) • Q h) 0 (hg.shift h) (by simp) (by simp; positivity)
    push_cast at a0 a1 ⊢
    set I := ‖∫ y, (g (y + h) : ℂ) * g y * e (-ph ((2 : ℝ) • Q h) 0 y)‖
    have hI : 0 ≤ I := norm_nonneg _
    have hk : ‖κ • h‖ ≤ ‖(2 : ℝ) • Q h‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hκ.le]
      have := hQ h
      have := norm_nonneg (Q h)
      norm_num; linarith
    have hp : (1 + ‖κ • h‖) ^ (n + 1) * I ≤ 2 ^ n * (C0 + C1) := by
      calc _ ≤ (1 + ‖(2 : ℝ) • Q h‖) ^ (n + 1) * I := by gcongr
        _ ≤ (2 ^ (n + 1 - 1) * (1 ^ (n + 1) + ‖(2 : ℝ) • Q h‖ ^ (n + 1))) * I := by
          gcongr; exact add_pow_le zero_le_one (norm_nonneg _) _
        _ = 2 ^ n * (‖(2 : ℝ) • Q h‖ ^ 0 * I + ‖(2 : ℝ) • Q h‖ ^ (n + 1) * I) := by simp; ring
        _ ≤ _ := by gcongr
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hp
  have hw' : Integrable (fun h : E => 2 ^ n * (C0 + C1) * (1 + ‖κ • h‖) ^ (-((n : ℝ) + 1))) :=
    ((integrable_comp_smul_iff volume (fun x : E => (1 + ‖x‖) ^ (-((n : ℝ) + 1))) hκ.ne').2
      hw).const_mul _
  calc ‖J‖ ^ 2 = ‖(‖J‖ ^ 2 : ℂ)‖ := by simp
    _ ≤ ∫ h, 2 ^ n * (C0 + C1) * (1 + ‖κ • h‖) ^ (-((n : ℝ) + 1)) := by
      rw [hsq]; exact norm_integral_le_of_norm_le hw' (ae_of_all _ hin)
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
        (fun x : E => (1 + ‖x‖) ^ (-((n : ℝ) + 1))) κ (hR := hκ.le), ← hn, smul_eq_mul]
      ring

end FourierSpectrum
