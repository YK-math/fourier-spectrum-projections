module

public import Mathlib

/-!
# The Fourier spectrum of orthogonal projections need not be almost surely constant

Definitions and statements.  A hyperplane `V` of `ℝ^d` is given by a unit normal `v`, so that
`V = v^⊥ = (ℝ ∙ v)ᗮ`, and "almost every" refers to the surface measure on the unit sphere.
-/

@[expose] public section

open MeasureTheory Module Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace FourierSpectrum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier transform `z ↦ ∫ exp (-2πi ⟨z, x⟩) dμ(x)` of a measure. -/
noncomputable def ft (μ : Measure V) (z : V) : ℂ :=
  ∫ x, Complex.exp (((2 * Real.pi * -⟪z, x⟫ : ℝ) : ℂ) * Complex.I) ∂μ

/-- The `(s, θ)`-energy of a measure on a `k`-dimensional space:
`(∫ |μ̂(z)|^(2/θ) |z|^(s/θ - k) dz)^θ` for `θ ≠ 0`, and `sup_z |μ̂(z)|² |z|^s` for `θ = 0`. -/
noncomputable def energy (s θ : ℝ) (μ : Measure V) : ℝ≥0∞ :=
  if θ = 0 then ⨆ z : V, ‖ft μ z‖ₑ ^ (2 : ℝ) * ‖z‖ₑ ^ s
  else (∫⁻ z : V, ‖ft μ z‖ₑ ^ (2 / θ) * ‖z‖ₑ ^ (s / θ - finrank ℝ V)) ^ θ

/-- The Fourier spectrum of a measure at `θ`: the supremum of the `s ≥ 0` of finite energy. -/
noncomputable def spectrum (θ : ℝ) (μ : Measure V) : ℝ≥0∞ :=
  ⨆ (s : ℝ≥0) (_ : energy s θ μ < ∞), (s : ℝ≥0∞)

/-- The Fourier spectrum of a set at `θ`: the supremum of `min (spectrum θ μ) (dim V)` over the
non-zero finite Borel measures `μ` with compact support contained in the set. -/
noncomputable def setSpectrum (θ : ℝ) (X : Set V) : ℝ≥0∞ :=
  ⨆ (μ : Measure V) (_ : IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ∃ C ⊆ X, IsCompact C ∧ μ Cᶜ = 0),
    min (spectrum θ μ) (finrank ℝ V)

/-- The orthogonal projection onto the hyperplane orthogonal to `v`. -/
noncomputable def proj (v : V) : V → (ℝ ∙ v)ᗮ := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto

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
  sorry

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
  sorry

end FourierSpectrum
