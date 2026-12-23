import Curvature.ProductSlab.Completed.CapTrace.Labels
import Curvature.ProductSlab.Completed.CapTrace.Selected
import Curvature.Strategy.PrefixWaves.AnnularWave

/-!
# The cap classes of the annular waves of a prefix

For Step 3 of `st:a28-optical-prefix:main`. At time zero the labelled product of prefix inputs has
the physical metric of the cutoff input, and its phases are the prepared seeds `a_- = U` and
`a_+ = -U(x,-ω)`. If the cap size is at most `ε_sel`, item (0) of
`st:active-inverse:selected:main` and `st:wave:cap-trace` bound the traces `(Φ,TΦ)|₀` of every
annular wave `Φ = S_σf` in the first and second energies by `C_in = (2π)^{3/2}C_sel`, for both
signs. In particular they have the norms of `E₀ ∩ E_*`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Angular.Frequency (Sign)
open Initial.Annulus (CutoffInput Parameters)
open Optical.NormalData (minus)
open Optical.NormalizedPhase.Interval
open Provisional
open Restart.Completed (Energy)
open RicciCoordinates (field)
open Strichartz (Annular partialD radialPower spectralNorm wave)
open Strichartz.CapTrace (CapBounded TraceClasses capConstant capPhase product_trace
  realization_bound)
open Strichartz.FixedFace (InitialClass WaveData energyOne energyTwo initial jointPhase)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The forward constant `C_in = (2π)^{3/2}C_sel` of the two initial estimates. -/
def forwardConstant (P : Choices p) : ℝ≥0 := capConstant (Real.toNNReal P.inverse.C)

theorem forwardConstant_coe (P : Choices p) :
    ((forwardConstant P : ℝ≥0) : ℝ) = (2 * Real.pi) ^ (3/2:ℝ) * P.inverse.C := by
  rw [forwardConstant,Strichartz.CapTrace.capConstant_coe,
    Real.coe_toNNReal _ (zero_le_one.trans P.inverse.one_le)]

variable {S d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} (I : Inputs P D hs S d z)

/-- The metric of the labelled product at time zero is the physical metric of the input. -/
theorem cap_matrix : I.labelled.form I.labelled.full (initial I.labelled.toFramed) =
    field D.h := by
  funext x
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  refine (labelled_form I.toGeometry _ x v w).trans ?_
  exact DFunLike.congr_fun (DFunLike.congr_fun (I.initial.metric x) v) w

/-- The phases of the labelled product at time zero are the two phases of the prepared seed. -/
theorem cap_seeds (σ : Sign) :
    capPhase (jointPhase I.labelled σ) (slice (initial I.labelled.toFramed)) =
      Initial.Inversion.p (Initial.Inversion.p (P.U D hs) minus) σ := by
  obtain ⟨h₁,h₂⟩ := Initial.SelectedInverse.signs (P.U D hs)
  obtain ⟨x,rfl | rfl⟩ := σ
  · refine Eq.trans (funext fun q => ?_) h₂.symm
    exact I.initial.incoming q.1 q.2
  · refine Eq.trans (funext fun q => ?_) h₁.symm
    exact I.initial.outgoing q.1 q.2

variable (he : D.d.η.toReal ≤ P.inverse.ε)
include he

/-- Item (0) of the selected cap theorem for one annular class and one sign on the cap of the
prefix, at the constant `C_sel`. -/
theorem cap_class (σ : Sign) {f : Space → ℂ} (hf : Annular f) :
    ∃ y : Energy, CapBounded D.h σ.val
      (capPhase (jointPhase I.labelled σ) (slice (initial I.labelled.toFramed))) f
      (Real.toNNReal P.inverse.C) y := by
  obtain ⟨m,r,hr⟩ := (P.inverse.inverse D he).inverse
  rw [cap_seeds I σ]
  exact realization_bound hf hr σ

variable {Λ K ε M η : ℝ} (hW : WaveData I.labelled Λ K ε M η) (σ : Sign)
include hW

/-- The traces of every annular wave of the prefix have the norms of `E₀ ∩ E_*`, and the two initial
energies are bounded by `C_in‖λf‖₂` and `C_in‖λ²f‖₂`. -/
theorem wave_traces {f : Space → ℂ} (hf : Annular f) :
    TraceNorms (fun x => wave (jointPhase I.labelled σ) f (initial I.labelled.toFramed,x))
        (fun x => partialD (I.labelled.setting I.labelled.full)
          (wave (jointPhase I.labelled σ) f) 0 (initial I.labelled.toFramed,x)) ∧
      energyOne I.labelled.toFramed I.labelled.full (wave (jointPhase I.labelled σ) f)
          (initial I.labelled.toFramed) ≤
        forwardConstant P * spectralNorm (radialPower 1 f) ∧
      energyTwo I.labelled.toFramed I.labelled.full (wave (jointPhase I.labelled σ) f)
          (initial I.labelled.toFramed) ≤
        forwardConstant P * spectralNorm (radialPower 2 f) := by
  have h := product_trace hW σ (cap_matrix I) (fun _ hf => cap_class I he σ hf) hf
  exact ⟨.of_classes h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

/-- The traces of all annular waves are classes in `Ḣ¹(dx) × L²(dx)`. -/
theorem wave_initial : InitialClass I.labelled σ :=
  Strichartz.CapTrace.initial_class hW σ (cap_matrix I) fun _ hf => cap_class I he σ hf

end Curvature.Strategy.PrefixWaves
