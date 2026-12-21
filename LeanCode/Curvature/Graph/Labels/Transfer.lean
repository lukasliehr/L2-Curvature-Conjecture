import Curvature.Graph.Labels.Transfer.Linear

/-!
# Scalar transfer from the working charts

The selection part of `st:fd030-3:labels`. The construction works
for any order and any real shift. `transferClasses` acts on general
measurable classes, `transfer_bound` estimates extended norms, and
`transferCLM` gives the bounded map of the mixed Banach spaces.
For compatible inputs, every order produces the same class.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)

section
variable (rank : Index S ↪ ℕ)
variable [IsManifold I ∞ Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : BilinearField I Y} (hg : IsRiemannian I g)

theorem transfer_unique {q : Index S → X → ℝ} {f : Y → ℝ}
    (h : ∀ i, f ∘ (label S i).symm =ᵐ[(patch S i).μ] q i) :
    transfer S rank q =ᵐ[volumeMeasure hg] f := by
  have hh (i : Index S) := chart_to_labels S hg i
    (P := fun x => f ((label S i).symm x) = q i x) (h i)
  filter_upwards [ae_all_iff.mpr hh] with y hy
  have he := hy _ (first_mem S rank y)
  rw [(label S _).left_inv (first_mem S rank y).1] at he
  exact he.symm

theorem transfer_independent (other : Index S ↪ ℕ) {q : Index S → X → ℝ}
    (h : Compatible S q) :
    transfer S rank q =ᵐ[volumeMeasure hg] transfer S other q :=
  transfer_unique S rank hg (transfer_agrees S other h)

end

set_option synthInstance.maxHeartbeats 80000
open scoped Curvature.Weighted.Elliptic

variable (rank : Index S ↪ ℕ)
variable [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (D : JacobiData Y)
variable (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
variable [MeasurableSpace Y] [BorelSpace Y]
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) {Λ : ℝ} (hc : E.Controlled g Λ)

variable (δ : ℝ)

theorem transferCLM_agrees {z : Sources S δ} {q : Index S → X → ℝ}
    (h : ∀ i, sourceValues S δ z i =ᵐ[(patch S i).μ] q i) (h' : Compatible S q)
    (i : Index S) :
    d.atlas.yRepr δ (transferCLM S rank D he hr d hc δ z) ∘ (label S i).symm
      =ᵐ[(patch S i).μ] q i := by
  have hh := transferCLM_repr S rank D he hr d hc δ h
  refine EventuallyEq.trans ?_ (transfer_agrees S rank h' i)
  exact ((chart_ae hg (label_atlas S i)).mp (ae_restrict_of_ae hh)).filter_mono
    (ae_mono (Measure.restrict_mono_set _ (working_target S i)))

theorem transferCLM_independent (other : Index S ↪ ℕ) {z : Sources S δ}
    {q : Index S → X → ℝ} (h : ∀ i, sourceValues S δ z i =ᵐ[(patch S i).μ] q i)
    (h' : Compatible S q) :
    transferCLM S rank D he hr d hc δ z = transferCLM S other D he hr d hc δ z :=
  d.atlas.y_ext δ ((transferCLM_repr S rank D he hr d hc δ h).trans
    ((transfer_independent S rank hg other h').trans
      (transferCLM_repr S other D he hr d hc δ h).symm))

end Curvature.Graph.Labels
