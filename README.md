# The Fourier spectrum of orthogonal projections need not be almost surely constant

A Lean 4 proof of a negative answer to a question of J. M. Fraser and A. E. de Orellana: for every `0 ≤ θ < 1` there are
a compact set and a probability measure whose orthogonal projections to hyperplanes do **not** have almost surely the
same Fourier spectrum at `θ`.

## Result

For a finite Borel measure `μ` on a `k`-dimensional Euclidean space, let `dim_F^θ μ` be the supremum of the `s ≥ 0` with

- `∫ |μ̂(z)|^(2/θ) |z|^(s/θ - k) dz < ∞` if `0 < θ ≤ 1`,
- `sup_z |μ̂(z)|² |z|^s < ∞` if `θ = 0`.

For a set `X`, let `dim_F^θ X` be the supremum of `min(dim_F^θ μ, k)` over the non-zero finite Borel measures `μ` with
compact support contained in `X`. The theorems are in the namespace `FourierSpectrum`.

- `not_ae_constant`. For every `θ₀ < 1` there are `d`, a compact set `K ⊆ ℝ^d` and a probability measure `μ` carried by
  `K` such that for **every** `θ ∈ [0, θ₀]` neither `dim_F^θ (P_v K)` nor `dim_F^θ (P_v μ)` is almost surely constant.
  Here `P_v` is the orthogonal projection to `v^⊥`, and `v` is a random unit vector.
- `exists_open_sets`. In dimension `d = 4n + 3` there are `K` and `μ` as above, and two non-empty open sets `U₁`, `U₂` of
  unit normals, such that for every `θ ∈ [0, 1]` both spectra are at least `4n` for `v ∈ U₁` and at most
  `2n + (2n + 1) θ` for `v ∈ U₂`. The two ranges are disjoint exactly when `θ < 2n / (2n + 1)`.

The question is [arXiv:2404.11179v3](https://arxiv.org/abs/2404.11179v3), Question 4.4: for a fixed Borel set or finite
Borel measure in `ℝ^d`, `1 ≤ k < d` and `θ ∈ [0, 1]`, is the Fourier spectrum at `θ` of the projection the same for almost
all `V ∈ G(d, k)`? See also [arXiv:2502.03926](https://arxiv.org/abs/2502.03926), Question 3.3.

## What is not proved

- Only projections to hyperplanes are treated, that is `k = d - 1`, and `d` grows as `θ₀ → 1`. Nothing is said about a
  given pair `(d, k)`, and in particular nothing about small `k`.
- "Almost every" refers to the surface measure on the unit sphere of normals. The invariant measure on `G(d, d - 1)` is
  proportional to its image under `v ↦ v^⊥`; this standard fact is not formalized.
- The informal note claims exact values of both spectra on the two open sets, examples for further pairs `(d, k)`, and
  statements at `θ = 1`. These are **not verified here**.

## Relation to earlier work

- The Fourier spectrum was introduced by J. M. Fraser. The question is due to Fraser and de Orellana.
- For `θ = 0`, the case of the Fourier dimension, a counterexample should also follow from a theorem of J. Denson,
  [arXiv:2606.25157](https://arxiv.org/abs/2606.25157), Theorem 1.1, on the Fourier dimension of submanifolds.
  That paper does not discuss projections.

A limited search in December 2026 found no earlier counterexample for
`0 < θ < 1` and no earlier Lean formalization.
MathSciNet, zbMATH and Semantic Scholar were not searched. This does not establish priority.

## Statements in Lean

| Lean | Meaning |
|---|---|
| `ft μ z` | `μ̂(z) = ∫ exp(-2πi⟨z, x⟩) dμ(x)` |
| `energy s θ μ` | the integral above raised to the power `θ`, or the supremum if `θ = 0` |
| `spectrum θ μ` | `dim_F^θ μ`, in `[0, ∞]` |
| `setSpectrum θ X` | `dim_F^θ X`, in `[0, ∞]` |
| `proj v` | the orthogonal projection onto `(ℝ ∙ v)ᗮ` |

## Method

The set is the piece `|x|² + |y|² ≤ 1` of the surface `(x, y) ↦ (x, y, |x|², |y|², ⟨x, y⟩)`, with `x, y ∈ ℝ^(2n)`. The
measure is the image of a smooth density.

- **Lower bound.** Near one normal, every frequency orthogonal to `v` gives a phase that is either non-stationary or has a
  Hessian of full rank `4n`. So the transform of the projected measure is `O(|ξ|^(-2n))`.
  (`Osc.lean`, `Decay.lean`, `Lower.lean`)
- **Upper bound.** Near the other normal there is a `(2n + 1)`-parameter family of frequencies orthogonal to `v` whose
  phases are `|t - x - h y|²` up to a constant. An average over scales is a kernel with non-zero mean, and this gives a
  lower bound for `|ν̂|` near the family for **every** measure `ν` on the projected set. Counting the parameters gives the
  bound for the spectrum. (`Kernel.lean`, `Upper.lean`, `Count.lean`)

This route is different from the one in the informal note: it uses no exact stationary phase formula.

## Files

- `Challenge.lean`: the definitions and the statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `FourierSpectrum/`: the development, using only Mathlib. `Main.lean` contains the theorems.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is
not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The counterexample and an informal proof were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) found the proof used here, wrote the Lean statements and proofs, and prepared this
repository. No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
