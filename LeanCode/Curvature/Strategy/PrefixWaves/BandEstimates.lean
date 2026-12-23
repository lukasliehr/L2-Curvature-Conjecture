import Curvature.Strategy.PrefixWaves.BandInputs

/-!
# The band estimates on a selected prefix

Step 4 of `st:a28-optical-prefix:main`. If the sources of the annular waves of both phases obey the
two spectral error bounds, the five estimates of `st:a20-fixed-bands:estimates` hold on every
Lebesgue measurable set of times in `[0,S]`, for every partition, every input with `λ²f ∈ L²(dξ)`
and every band. The constant is one explicit function of `C_W = 10⁶K_W²`, the weight `η_*`, the
forward constant `C_in`, the number of the error bounds and `C_H = C₄`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Angular.Frequency (Sign)
open Initial.Annulus (CutoffInput Parameters)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Provisional
open Strichartz (radialPower secondD spatialD spectralNorm wave windowMixed windowNorm)
open Strichartz.FixedFace (BandPartition WaveData bandConstant bandPiece cutLabels slabPhase)
open TimeCut (restricted)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d Λ : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The conclusions of `st:a20-fixed-bands:estimates` on the product of prefix inputs, for the phase
`u_σ`, the partition ψ and the constant C. The set T is any Lebesgue measurable set of times in
`[0,S]`, and B is any Borel set in `[0,S]` which agrees with T up to a null set. With `μ = 2^p` and
`b = ‖λ²f_p‖₂` the arrays of the first and second derivatives of the wave of the band p are
continuous and lie in `L⁴` over the times B, with the bounds `Cμ^{-1/2}b` and `Cμ^{1/2}b` for
`p ≥ 0`, and `Cμ^{-1/4}b`, `Cμ^{1/4}b` and `Cμ^{1/14}b` in `L²(B;L⁷(Σ_t))` for `p < 0`. -/
def BandEstimates (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) (σ : Sign) (C : ℝ)
    (ψ : ℝ → ℝ) : Prop :=
  let K := Time.Domain.closedInterval (I.uniform hc).length
  let R := (I.uniform hc).cutting (I.uniform hc).length Subset.rfl
  letI := R.charts
  letI := R.manifold
  letI := TimeCut.leafCharts (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl
  let F := (I.uniform hc).framed_slab (I.uniform hc).length Subset.rfl
  let Ψ := cutLabels (I.uniform hc) I.labelled.toFramed
  ∀ {f : Space → ℂ}, MemLp (radialPower 2 f) 2 volume → ∀ (p : ℤ) {T : Set ℝ},
    NullMeasurableSet T volume → T ⊆ Icc 0 S →
    let Φ := wave (slabPhase I.labelled Ψ σ) (bandPiece ψ f p)
    let μ : ℝ := (2:ℝ) ^ p
    let b := spectralNorm (radialPower 2 (bandPiece ψ f p))
    b < ⊤ ∧ Continuous (spatialD F.setting Φ) ∧ Continuous (secondD F.setting Φ) ∧
      (∃ B ⊆ Icc 0 S, MeasurableSet B ∧ B =ᵐ[volume] T) ∧
      ∀ B ⊆ Icc 0 S, MeasurableSet B → B =ᵐ[volume] T →
        MemLp (spatialD F.setting Φ) 4 (F.slab.spaceVolume.restrict
          (restricted (cutClock (I.uniform hc).times) K ⁻¹' B)) ∧
        MemLp (secondD F.setting Φ) 4 (F.slab.spaceVolume.restrict
          (restricted (cutClock (I.uniform hc).times) K ⁻¹' B)) ∧
        (0 ≤ p →
          windowNorm F B 4 (spatialD F.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (-(1/2):ℝ)) * b ∧
          windowNorm F B 4 (secondD F.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/2:ℝ)) * b) ∧
        (p < 0 →
          windowNorm F B 4 (spatialD F.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (-(1/4):ℝ)) * b ∧
          windowNorm F B 4 (secondD F.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/4:ℝ)) * b ∧
          windowMixed F B 2 7 (spatialD F.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/14:ℝ)) * b)

/-- The five band estimates for one phase of face records. The error bounds are used at the number
N, the traces of the frame Hessian at the number C, and the phases satisfy (D1)–(D5) and are
aligned. -/
theorem band_conclusions {I : Inputs P D hs S d z} {k : RecordConstants} (F : FaceRecords k I)
    (he : D.d.η.toReal ≤ P.inverse.ε) {K₀ ε M η : ℝ} (hW : WaveData I.labelled Λ K₀ ε M η)
    (H : AlignedPhases I) {C : ℝ}
    (ht : F.signedFaces.RestrictedBounds (I.uniform F.normal.comparison).length Subset.rfl C)
    {σ : Sign} {N : ℝ≥0} (hN : ErrorBounds I σ N) {ψ : ℝ → ℝ} (hψ : BandPartition ψ)
    (hc : Compared I.toFramed k.normal) :
    BandEstimates I hc σ (bandConstant (Strichartz.FixedFace.waveConstant K₀) η.toNNReal
      (forwardConstant P) N C.toNNReal C.toNNReal) ψ := by
  unfold BandEstimates
  intro K R
  letI := R.charts
  letI := R.manifold
  letI := TimeCut.leafCharts (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl
  intro G Ψ f hf p T hT hs
  exact ((input_labels I hc).band_estimates hW (band_inputs F he hW H ht hN) hψ hf p hT hs).2

end Curvature.Strategy.PrefixWaves
