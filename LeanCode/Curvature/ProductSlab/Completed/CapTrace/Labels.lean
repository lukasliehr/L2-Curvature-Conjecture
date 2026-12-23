import Curvature.ProductSlab.Completed.CapTrace.Slab
import Curvature.Strichartz.FixedFace.LabelEnergy

/-!
# The initial hypotheses in normal labels

For `st:wave:cap-trace`. On a framed maximal slab with the normal labels of the product data, the
traces of the half-waves belong to `Ḣ¹(dx) × L²(dx)` for all annular classes and the hypotheses
(I1), (I2) hold for the phases of the product, with the constant `(2π)^{3/2}C`. These are the
initial inputs of `st:a20-fixed-bands:estimates`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.CapTrace

open Angular (Space)
open Angular.Frequency (Sign)
open FixedFace (InitialClass NormalLabels WaveData homOne_iff initial jointPhase slabPhase)
open Harmonic (X)
open Optical.NormalizedPhase.Interval
open Parabolic.Graph (Field)
open ProductSlab (Data)
open Restart.Completed (Energy)
open RicciCoordinates (field)
open Temporal (Leaf)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4

variable {S : ℝ} {D : Data S} {Λ K ε m η : ℝ} (hW : WaveData D Λ K ε m η) (σ : Sign) {g : Field}
    (hg : D.form D.full (initial D.toFramed) = field g) {c : ℝ≥0}
    (hy : ∀ f, Annular f → ∃ y : Energy,
      CapBounded g σ.val (capPhase (jointPhase D σ) (slice (initial D.toFramed))) f c y)
include hW hg hy

/-- The traces of all half-waves are energy classes. -/
theorem initial_class : InitialClass D σ := fun _ hf => by
  have key := product_trace hW σ hg hy hf
  exact ⟨(homOne_iff key.2.2.1.smooth_position).mpr ⟨key.2.2.1.position,key.2.2.1.gradient⟩,
    key.2.2.1.velocity⟩

universe w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {G : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ}
    {o : DivCurl.TimeOrientation A₄ G} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] {h : Atoms.FramedSlab G J t 0 S o}
    {Ψ : M ≃ₜ D.full.J × Space} (L : NormalLabels h D.toFramed Ψ)
include L

/-- (I1) and (I2) at `(2π)^{3/2}C` for the phase `u_σ` in the normal labels. -/
theorem label_inputs : Inputs.I1 h (slabPhase D Ψ σ) (capConstant c) ∧
    Inputs.I2 h (slabPhase D Ψ σ) (capConstant c) :=
  ⟨fun _ hf => (L.first_data hW hf).trans_le (product_trace hW σ hg hy hf).2.2.2.1,
    fun _ hf => (L.second_data hW hf).trans_le (product_trace hW σ hg hy hf).2.2.2.2⟩

end Curvature.Strichartz.CapTrace
