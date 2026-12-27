module

public import Mathlib

/-!
# The Fourier spectrum of measures and sets

Definitions follow Fraser and de Orellana, arXiv 2404.11179, Sections 1.1 and 2.3.
-/

@[expose] public section

open MeasureTheory Module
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

end FourierSpectrum
