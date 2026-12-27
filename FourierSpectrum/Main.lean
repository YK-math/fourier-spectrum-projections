module

public import FourierSpectrum.Count
public import FourierSpectrum.Lower

/-!
# Two open sets of hyperplanes with different spectra
-/

@[expose] public section

open MeasureTheory Module Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace FourierSpectrum

variable {m : ℕ}

section General

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

lemma norm_np : ‖(np : Amb m)‖ = 1 := by
  have h : ‖(np : Amb m)‖ ^ 2 = 1 := by
    rw [normsq_amb]
    simp [np]
    ring_nf
    norm_num
  nlinarith [norm_nonneg (np : Amb m)]

lemma norm_nm : ‖(nm : Amb m)‖ = 1 := by
  have h : ‖(nm : Amb m)‖ ^ 2 = 1 := by
    rw [normsq_amb]
    simp [nm]
  nlinarith [norm_nonneg (nm : Amb m)]

lemma ne_zero_of_near {L : Amb m ≃ₗᵢ[ℝ] D} {v : D} {w : Amb m} (hw : ‖w‖ = 1)
    (h : ‖L.symm v - w‖ < 1) : v ≠ 0 := by
  rintro rfl
  simp [hw] at h

lemma finrank_compl (hD : finrank ℝ D = 2 * m + 3) {v : D} (hv : v ≠ 0) :
    finrank ℝ (ℝ ∙ v)ᗮ = 2 * m + 2 := by
  haveI : Fact (finrank ℝ D = (2 * m + 2) + 1) := ⟨by omega⟩
  exact Submodule.finrank_orthogonal_span_singleton hv

/-- Near `np` the spectra are at least `2m`. -/
theorem lower_near (hD : finrank ℝ D = 2 * m + 3) (L : Amb m ≃ₗᵢ[ℝ] D) {v : D}
    (hv : ‖L.symm v - np‖ ≤ 1 / 100) {θ : ℝ} (h0 : 0 ≤ θ) :
    ((2 * m : ℕ) : ℝ≥0∞) ≤ spectrum θ ((mu L).map (proj v)) ∧
      ((2 * m : ℕ) : ℝ≥0∞) ≤ setSpectrum θ (proj v '' piece L) := by
  have hv0 : v ≠ 0 := ne_zero_of_near norm_np (hv.trans_lt (by norm_num))
  have hV := finrank_compl hD hv0
  haveI : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hpm : Measurable (proj v) := (proj_continuous v).measurable
  haveI : IsProbabilityMeasure ((mu L).map (proj v)) :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
  obtain ⟨C, hC, H⟩ := decay L
  have h := le_spectrum (m := m) ((mu L).map (proj v)) hC (H v hv) h0
  refine ⟨h, ?_⟩
  have hK := (piece_compact L).image (proj_continuous v)
  refine le_trans (le_min h ?_) (le_iSup₂ (f := fun (μ : Measure (ℝ ∙ v)ᗮ)
    (_ : IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ∃ C ⊆ proj v '' piece L, IsCompact C ∧ μ Cᶜ = 0) =>
      min (spectrum θ μ) (finrank ℝ (ℝ ∙ v)ᗮ)) ((mu L).map (proj v))
      ⟨inferInstance, IsProbabilityMeasure.ne_zero _, _, subset_rfl, hK, ?_⟩)
  · rw [hV]; exact_mod_cast (by omega : 2 * m ≤ 2 * m + 2)
  · rw [Measure.map_apply hpm hK.measurableSet.compl]
    exact measure_mono_null (t := (piece L)ᶜ) (fun x hx hxK => hx (mem_image_of_mem _ hxK)) (mu_piece L)

/-- Near `nm` the spectra are at most `m + (m + 1) θ`. -/
theorem upper_near {n : ℕ} (hm : m = 2 * n) (hD : finrank ℝ D = 2 * m + 3)
    (L : Amb m ≃ₗᵢ[ℝ] D) : ∃ ε > 0, ∀ v : D, ‖L.symm v - nm‖ ≤ ε → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    spectrum θ ((mu L).map (proj v)) ≤ ENNReal.ofReal (m + (m + 1) * θ) ∧
      setSpectrum θ (proj v '' piece L) ≤ ENNReal.ofReal (m + (m + 1) * θ) := by
  obtain ⟨ε, hε, c, hc, R₀, hR₀, H⟩ := exists_family hm L
  refine ⟨min ε (1 / 2), by positivity, fun v hv θ h0 h1 => ?_⟩
  obtain ⟨q, hq⟩ := H v (hv.trans (min_le_left _ _))
  have hv0 : v ≠ 0 :=
    ne_zero_of_near norm_nm ((hv.trans (min_le_right _ _)).trans_lt (by norm_num))
  have hpm : Measurable (proj v) := (proj_continuous v).measurable
  haveI : IsProbabilityMeasure ((mu L).map (proj v)) :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
  have hK := (piece_compact L).image (proj_continuous v)
  constructor
  · refine spectrum_le hm hv0 hD hc hR₀ hq _ (IsProbabilityMeasure.ne_zero _) ?_ h0 h1
    rw [ae_iff]
    change (mu L).map (proj v) (proj v '' piece L)ᶜ = 0
    rw [Measure.map_apply hpm hK.measurableSet.compl]
    exact measure_mono_null (t := (piece L)ᶜ) (fun x hx hxK => hx (mem_image_of_mem _ hxK)) (mu_piece L)
  · refine iSup₂_le fun ν hν => (min_le_left _ _).trans ?_
    obtain ⟨hf, hν0, C, hC, -, hνC⟩ := hν
    refine spectrum_le hm hv0 hD hc hR₀ hq ν hν0 ?_ h0 h1
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.2 hC) hνC

end General

/-- **Quantitative counterexample.**  In dimension `d = 4n + 3` there are a compact set `K`, a
probability measure `μ` carried by `K`, and two non-empty open sets `U₁`, `U₂` of unit normals such
that for every `θ ∈ [0, 1]` the projections to `v^⊥` have Fourier spectrum at least `4n` for
`v ∈ U₁` and at most `2n + (2n + 1) θ` for `v ∈ U₂`, both for the measure and for the set. -/
theorem exists_open_sets (n d : ℕ) (hd : d = 4 * n + 3) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d)))
      (U₁ U₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
      IsCompact K ∧ IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      IsOpen U₁ ∧ U₁.Nonempty ∧ IsOpen U₂ ∧ U₂.Nonempty ∧
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (∀ v ∈ U₁, ((4 * n : ℕ) : ℝ≥0∞) ≤ spectrum θ (μ.map (proj v.1)) ∧
          ((4 * n : ℕ) : ℝ≥0∞) ≤ setSpectrum θ (proj v.1 '' K)) ∧
        (∀ v ∈ U₂, spectrum θ (μ.map (proj v.1)) ≤ ENNReal.ofReal (2 * n + (2 * n + 1) * θ) ∧
          setSpectrum θ (proj v.1 '' K) ≤ ENNReal.ofReal (2 * n + (2 * n + 1) * θ)) := by
  have hA : finrank ℝ (Amb (2 * n)) = d := by
    have h1 : finrank ℝ (Amb (2 * n)) = finrank ℝ (Par (2 * n)) + 3 := by
      rw [(WithLp.linearEquiv 2 ℝ (Par (2 * n) × EuclideanSpace ℝ (Fin 3))).finrank_eq,
        finrank_prod]
      simp
    rw [h1, finrank_par]; omega
  let L : Amb (2 * n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ (Amb (2 * n))).reindex (finCongr hA)).repr
  have hD : finrank ℝ (EuclideanSpace ℝ (Fin d)) = 2 * (2 * n) + 3 := by simp; omega
  obtain ⟨ε, hε, H⟩ := upper_near rfl hD L
  have hop : ∀ (w : Amb (2 * n)) (r : ℝ), IsOpen
      {v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖L.symm v.1 - w‖ < r} := fun w r =>
    isOpen_lt (by have := L.symm.continuous; fun_prop) continuous_const
  have hne : ∀ (w : Amb (2 * n)) (r : ℝ), ‖w‖ = 1 → 0 < r →
      {v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖L.symm v.1 - w‖ < r}.Nonempty :=
    fun w r hw hr => ⟨⟨L w, by simp [hw]⟩, by simpa using hr⟩
  refine ⟨piece L, mu L, {v | ‖L.symm v.1 - np‖ < 1 / 100}, {v | ‖L.symm v.1 - nm‖ < ε},
    piece_compact L, inferInstance, mu_piece L, hop _ _, hne _ _ norm_np (by norm_num),
    hop _ _, hne _ _ norm_nm hε, fun θ hθ => ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
  · have := lower_near hD L (le_of_lt hv) hθ.1
    rwa [← mul_assoc] at this
  · have := H v.1 (le_of_lt hv) θ hθ.1 hθ.2
    push_cast at this
    exact this

/-- Two non-empty open sets with separated values exclude an almost sure constant. -/
lemma not_ae_const {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {P : Measure X}
    [P.IsOpenPosMeasure] {f : X → ℝ≥0∞} {U₁ U₂ : Set X} (h1 : IsOpen U₁) (h1' : U₁.Nonempty)
    (h2 : IsOpen U₂) (h2' : U₂.Nonempty) {a b : ℝ≥0∞} (hab : b < a) (ha : ∀ v ∈ U₁, a ≤ f v)
    (hb : ∀ v ∈ U₂, f v ≤ b) : ¬ ∃ c, ∀ᵐ v ∂P, f v = c := by
  rintro ⟨c, hc⟩
  have key : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ v ∈ U, f v = c := fun U hU hU' => by
    by_contra hcon
    push Not at hcon
    exact (hU.measure_pos P hU').ne' (measure_mono_null (fun v hv => hcon v hv) (ae_iff.1 hc))
  obtain ⟨v, hv, e⟩ := key U₁ h1 h1'
  obtain ⟨w, hw, e'⟩ := key U₂ h2 h2'
  exact absurd ((ha v hv).trans (e.trans e'.symm).le |>.trans (hb w hw)) (not_le.2 hab)

/-- **Main theorem.**  For every `θ₀ < 1` there are a dimension `d`, a compact set `K ⊆ ℝ^d` and a
probability measure `μ` carried by `K` such that for no `θ ∈ [0, θ₀]` is the Fourier spectrum at
`θ` of the projection to the hyperplane `v^⊥` almost surely constant in the unit normal `v`,
neither for the set `K` nor for the measure `μ`. -/
theorem not_ae_constant (θ₀ : ℝ) (hθ₀ : θ₀ < 1) :
    ∃ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d))),
      2 ≤ d ∧ IsCompact K ∧ IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ θ₀ →
        (¬ ∃ c : ℝ≥0∞, ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere,
          setSpectrum θ (proj v.1 '' K) = c) ∧
        (¬ ∃ c : ℝ≥0∞, ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere,
          spectrum θ (μ.map (proj v.1)) = c) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - θ₀))
  obtain ⟨K, μ, U₁, U₂, hK, hμ, hμK, o1, n1, o2, n2, H⟩ := exists_open_sets n _ rfl
  refine ⟨_, K, μ, by omega, hK, hμ, hμK, fun θ h0 h1 => ?_⟩
  have hlt : ENNReal.ofReal (2 * n + (2 * n + 1) * θ) < ((4 * n : ℕ) : ℝ≥0∞) := by
    have h3 : 0 < 1 - θ₀ := by linarith
    have h4 : 1 < n * (1 - θ₀) := (div_lt_iff₀ h3).1 hn
    have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [← ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 h5]
  obtain ⟨A, B⟩ := H θ ⟨h0, by linarith⟩
  exact ⟨not_ae_const o1 n1 o2 n2 hlt (fun v hv => (A v hv).2) (fun v hv => (B v hv).2),
    not_ae_const o1 n1 o2 n2 hlt (fun v hv => (A v hv).1) (fun v hv => (B v hv).1)⟩

end FourierSpectrum
