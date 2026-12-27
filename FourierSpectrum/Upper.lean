module

public import FourierSpectrum.Kernel
public import FourierSpectrum.Model

/-!
# The upper bound for every measure on the projected surface
-/

@[expose] public section

open MeasureTheory Module Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FourierSpectrum

section ft
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma ft_eq (μ : Measure V) (z : V) : ft μ z = ∫ x, e (-⟪z, x⟫) ∂μ := rfl

lemma ft_continuous (μ : Measure V) [IsFiniteMeasure μ] : Continuous (ft μ) := by
  unfold ft
  refine continuous_of_dominated (bound := fun _ => 1) (fun z => ?_) (fun z => ?_)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun x => (norm_e _).le
  · fun_prop

lemma norm_ft_le (μ : Measure V) [IsFiniteMeasure μ] (z : V) : ‖ft μ z‖ ≤ μ.real univ := by
  rw [ft_eq]
  refine (norm_integral_le_of_norm_le (integrable_const 1) (ae_of_all _ fun x => (norm_e _).le)).trans
    (by simp)

lemma proj_eq {v w : V} (h : ⟪w, v⟫ = 0) : ((proj v w : (ℝ ∙ v)ᗮ) : V) = w := by
  have : w ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.2 h
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, this⟩ |> congrArg Subtype.val

lemma inner_proj (v w : V) (z : (ℝ ∙ v)ᗮ) : ⟪z, proj v w⟫ = ⟪(z : V), w⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left z w

lemma norm_proj_le (v w : V) : ‖proj v w‖ ≤ ‖w‖ :=
  Submodule.norm_orthogonalProjectionOnto_apply_le _ w

lemma proj_continuous (v : V) : Continuous (proj v) := ContinuousLinearMap.continuous _
end ft

/-- The parameters `(ρ, t)` of the averages. -/
noncomputable def pbox (m : ℕ) : Set (ℝ × Y m) := Icc 1 2 ×ˢ closedBall 0 4

lemma pbox_compact (m : ℕ) : IsCompact (pbox m) := isCompact_Icc.prod (isCompact_closedBall _ _)
lemma pbox_meas (m : ℕ) : MeasurableSet (pbox m) := (pbox_compact m).measurableSet

variable {m : ℕ} {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

/-- The compact piece of the surface. -/
noncomputable def piece (L : Amb m ≃ₗᵢ[ℝ] D) : Set D := (fun X => L (surf X)) '' closedBall 0 1

lemma piece_compact (L : Amb m ≃ₗᵢ[ℝ] D) : IsCompact (piece L) :=
  (isCompact_closedBall _ _).image (L.continuous.comp surf_continuous)

/-- A family of frequencies in the hyperplane `v^⊥` with a lower bound on averages. -/
structure Family (v : D) (P : Set (ℝ ∙ v)ᗮ) (q : Y m → (ℝ ∙ v)ᗮ) (n : ℕ) (c η R₀ : ℝ) :
    Prop where
  cont : Continuous q
  sep : ∀ t t' : Y m, ‖t‖ ≤ 4 → ‖t'‖ ≤ 4 → ∀ ρ ρ' α : ℝ, 1 ≤ ρ → ‖ρ • q t - ρ' • q t'‖ ≤ α →
    |ρ - ρ'| ≤ α ∧ ρ * ‖t - t'‖ ≤ 5 * α
  ge : ∀ t, ‖t‖ ≤ 4 → 1 ≤ ‖q t‖
  le : ∀ t, ‖t‖ ≤ 4 → ‖q t‖ ≤ 20
  avg : ∀ ν : Measure (ℝ ∙ v)ᗮ, IsFiniteMeasure ν → (∀ᵐ y ∂ν, y ∈ P) → ∀ R ≥ R₀, ∀ ζ, ‖ζ‖ ≤ η →
    c * ν.real univ * (R ^ n)⁻¹ ≤ ∫ p in pbox m, ‖ft ν (ζ - (R * p.1) • q p.2)‖

theorem exists_family {n : ℕ} (hm : m = 2 * n) (L : Amb m ≃ₗᵢ[ℝ] D) :
    ∃ ε > 0, ∃ c > 0, ∃ R₀ ≥ 1, ∀ v : D, ‖L.symm v - nm‖ ≤ ε →
      ∃ q : Y m → (ℝ ∙ v)ᗮ, Family v (proj v '' piece L) q n c (1 / 200) R₀ := by
  have hfr : finrank ℝ (Y m) = 2 * n := by simp [hm]
  have hk : 0 < ‖kc (Y m)‖ := norm_pos_iff.2 (kc_ne_zero hfr)
  obtain ⟨δ, hδ, R₀, hR₀, hK⟩ := kernel_perturb hfr (ε := ‖kc (Y m)‖ / 4) (by positivity)
  refine ⟨min (1 / 100) (δ / 8), by positivity, ‖kc (Y m)‖ / 2, by positivity, R₀, hR₀,
    fun v hv => ?_⟩
  set ε := min (1 / 100) (δ / 8) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 100 := min_le_left _ _
  have hε2 : 8 * ε ≤ δ := by have : ε ≤ δ / 8 := min_le_right _ _; linarith
  obtain ⟨H, hH, hH1, hH2⟩ := exists_corr hε1 hv
  have hHc : Continuous H := hH.continuous
  set q : Y m → (ℝ ∙ v)ᗮ := fun t => proj v (L (freq t (H t))) with hq
  have hfc : Continuous fun t => freq t (H t) := by unfold freq am mk; fun_prop
  have hqc : Continuous q := (proj_continuous v).comp (L.continuous.comp hfc)
  have hqv : ∀ t, ‖t‖ ≤ 4 → ((q t : (ℝ ∙ v)ᗮ) : D) = L (freq t (H t)) := by
    intro t ht
    refine proj_eq ?_
    rw [← L.apply_symm_apply v, L.inner_map_map]
    exact hH2 t ht
  have hqn : ∀ t, ‖t‖ ≤ 4 → ‖q t‖ = ‖freq t (H t)‖ := by
    intro t ht; rw [← L.norm_map, ← hqv t ht]; rfl
  refine ⟨q, hqc, ?_, ?_, ?_, ?_⟩
  · intro t t' ht ht' ρ ρ' α hρ h
    refine freq_sep (h := H t) (h' := H t') hρ ht' ?_
    refine le_of_eq_of_le ?_ h
    rw [← L.norm_map, map_sub, map_smul, map_smul, ← hqv t ht, ← hqv t' ht']
    rfl
  · intro t ht; rw [hqn t ht]; exact freq_ge _ _
  · intro t ht; rw [hqn t ht]; exact freq_le ht (hH1 t ht)
  intro ν hν hP R hR ζ hζ
  have hR1 : 1 ≤ R := hR₀.trans hR
  set C : ℂ := ((R ^ n)⁻¹ : ℝ) * kc (Y m) with hC
  have hCn : ‖C‖ = (R ^ n)⁻¹ * ‖kc (Y m)‖ := by
    rw [hC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let Φ : (ℝ × Y m) → (ℝ ∙ v)ᗮ → ℂ := fun p y =>
    (psi p.1 : ℂ) * e (R * p.1 * ‖p.2‖ ^ 2) * e (-⟪ζ - (R * p.1) • q p.2, y⟫)
  have hΦc : Continuous (Function.uncurry Φ) := by
    have := psi_cont
    simp only [Φ, Function.uncurry_def]
    fun_prop
  haveI : IsFiniteMeasure (volume.restrict (pbox m)) :=
    ⟨by simpa using (pbox_compact m).measure_lt_top⟩
  have hΦi : Integrable (Function.uncurry Φ) ((volume.restrict (pbox m)).prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hΦc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Φ, Function.uncurry_def, norm_mul, norm_e, mul_one, Complex.norm_real]
    rw [Real.norm_of_nonneg psi.nonneg]
    exact psi.le_one
  -- the integral over the parameters
  have hin : ∀ y ∈ proj v '' piece L,
      ‖(∫ p in pbox m, Φ p y) - C‖ ≤ ‖C‖ / 2 := by
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    have hX' : ‖X‖ ≤ 1 := by simpa using hX
    set y := proj v (L (surf X)) with hy
    obtain ⟨t₀, ht₀, hG⟩ := exists_centre hε0.le hε1 hH hH1 hX'
    set G : Y m → Y m := fun t => t - X.fst - H t • X.snd with hGdef
    have hGc : Continuous G := by fun_prop
    have hK' := hK R hR G t₀ hGc ht₀ fun t => (hG t).trans (by gcongr)
    have hyn : ‖y‖ ≤ 4 := (norm_proj_le _ _).trans (by rw [L.norm_map]; exact surf_norm_le hX')
    have h1 : ∫ p in pbox m, Φ p y =
        e (-⟪ζ, y⟫) * ∫ t in closedBall (0 : Y m) 4, ker (R * ‖G t‖ ^ 2) := by
      have e1 : ∀ p ∈ pbox m, Φ p y = e (-⟪ζ, y⟫) * ((psi p.1 : ℂ) * e (p.1 * (R * ‖G p.2‖ ^ 2))) := by
        rintro ⟨ρ, t⟩ ⟨-, ht⟩
        have ht : ‖t‖ ≤ 4 := by simpa using ht
        have h2 : ⟪q t, y⟫ + ‖t‖ ^ 2 = ‖G t‖ ^ 2 := by
          rw [← freq_surf, hy, inner_proj, hqv t ht, L.inner_map_map]
        simp only [Φ]
        have h4 : R * ρ * ‖t‖ ^ 2 + -⟪ζ - (R * ρ) • q t, y⟫ = -⟪ζ, y⟫ + ρ * (R * ‖G t‖ ^ 2) := by
          rw [← h2, inner_sub_left, real_inner_smul_left]; ring
        rw [mul_assoc, ← e_add, h4, e_add]; ring
      have hcc : Continuous (fun p : ℝ × Y m => (psi p.1 : ℂ) * e (p.1 * (R * ‖G p.2‖ ^ 2))) := by
        have := psi_cont
        fun_prop
      rw [setIntegral_congr_fun (pbox_meas m) e1, integral_const_mul]
      congr 1
      unfold pbox
      have hi : Integrable (fun p : ℝ × Y m => (psi p.1 : ℂ) * e (p.1 * (R * ‖G p.2‖ ^ 2)))
          ((volume.restrict (Icc 1 2)).prod (volume.restrict (closedBall 0 4))) := by
        rw [Measure.prod_restrict]
        exact hcc.continuousOn.integrableOn_compact (pbox_compact m)
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
      congr 1; ext t
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
      simp [psi_eq_zero hρ]
    have h3 : ‖e (-⟪ζ, y⟫) - 1‖ ≤ 1 / 4 := by
      refine (norm_e_sub_one_le _).trans ?_
      rw [abs_neg]
      have := (abs_real_inner_le_norm ζ y).trans (mul_le_mul hζ hyn (norm_nonneg _) (by norm_num))
      have := Real.pi_lt_d2
      nlinarith [Real.pi_pos, abs_nonneg ⟪ζ, y⟫]
    rw [h1]
    set T := ∫ t in closedBall (0 : Y m) 4, ker (R * ‖G t‖ ^ 2) with hT
    calc ‖e (-⟪ζ, y⟫) * T - C‖ = ‖e (-⟪ζ, y⟫) * (T - C) + (e (-⟪ζ, y⟫) - 1) * C‖ := by
          congr 1; ring
      _ ≤ ‖e (-⟪ζ, y⟫) * (T - C)‖ + ‖(e (-⟪ζ, y⟫) - 1) * C‖ := norm_add_le _ _
      _ ≤ ‖kc (Y m)‖ / 4 * (R ^ n)⁻¹ + 1 / 4 * ‖C‖ := by
          rw [norm_mul, norm_mul, norm_e, one_mul]; gcongr
      _ = ‖C‖ / 2 := by rw [hCn]; ring
  have hswap : ∫ p in pbox m, (psi p.1 : ℂ) * e (R * p.1 * ‖p.2‖ ^ 2) *
      ft ν (ζ - (R * p.1) • q p.2) = ∫ y, (∫ p in pbox m, Φ p y) ∂ν := by
    rw [← integral_integral_swap hΦi]
    congr 1; ext p
    simp only [Φ, ft_eq]
    rw [integral_const_mul]
  have hfc2 : Continuous fun p : ℝ × Y m => ft ν (ζ - (R * p.1) • q p.2) :=
    (ft_continuous ν).comp (by fun_prop)
  have hA : ‖∫ y, (∫ p in pbox m, Φ p y) ∂ν‖ ≤ ∫ p in pbox m, ‖ft ν (ζ - (R * p.1) • q p.2)‖ := by
    rw [← hswap]
    refine norm_integral_le_of_norm_le (hfc2.norm.continuousOn.integrableOn_compact (pbox_compact m))
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg psi.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) psi.le_one
  have hB : ‖(∫ y, (∫ p in pbox m, Φ p y) ∂ν) - ν.real univ * C‖ ≤ ν.real univ * (‖C‖ / 2) := by
    have h1 : (ν.real univ : ℂ) * C = ∫ _, C ∂ν := by simp
    have h2 : Integrable (fun y => ∫ p in pbox m, Φ p y) ν := hΦi.integral_prod_right
    rw [h1, ← integral_sub h2 (integrable_const _)]
    refine (norm_integral_le_of_norm_le (integrable_const (‖C‖ / 2)) ?_).trans (by simp)
    filter_upwards [hP] with y hy using hin y hy
  have hD := norm_sub_norm_le ((ν.real univ : ℂ) * C) (∫ y, (∫ p in pbox m, Φ p y) ∂ν)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at hD
  have : ‖kc (Y m)‖ / 2 * ν.real univ * (R ^ n)⁻¹ = ν.real univ * ‖C‖ - ν.real univ * (‖C‖ / 2) := by
    rw [hCn]; ring
  rw [this]
  linarith

end FourierSpectrum
