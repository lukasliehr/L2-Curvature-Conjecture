import Curvature.Graph.Labels.Transfer.Representatives

/-!
# Selection as a linear map of measurable classes

No integrability or compatibility assumption is imposed on the input
classes. Agreement on overlaps recovers the input in every chart.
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

variable (rank : Index S ↪ ℕ)

abbrev Inputs := ∀ i, X →ₘ[(patch S i).μ] ℝ

def values (z : Inputs S) (i : Index S) : X → ℝ := z i

theorem values_measurable (z : Inputs S) (i : Index S) :
    AEStronglyMeasurable (values S z i) (patch S i).μ := (z i).aestronglyMeasurable

variable [IsManifold I ∞ Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : BilinearField I Y} (hg : IsRiemannian I g)

def classOf (z : Inputs S) : Y →ₘ[volumeMeasure hg] ℝ :=
  AEEqFun.mk _ (transfer_measurable S rank hg (values_measurable S z))

theorem classOf_ae (z : Inputs S) :
    ⇑(classOf S rank hg z) =ᵐ[volumeMeasure hg] transfer S rank (values S z) :=
  AEEqFun.coeFn_mk _ _

def transferClasses : Inputs S →ₗ[ℝ] (Y →ₘ[volumeMeasure hg] ℝ) where
  toFun := classOf S rank hg
  map_add' z v := by
    have he : ∀ i, values S (z+v) i =ᵐ[(patch S i).μ] (values S z + values S v) i :=
      fun i => AEEqFun.coeFn_add (z i) (v i)
    apply AEEqFun.ext
    refine (classOf_ae S rank hg _).trans ((transfer_congr S rank hg he).trans ?_)
    rw [map_add]
    exact ((classOf_ae S rank hg z).symm.add (classOf_ae S rank hg v).symm).trans
      (AEEqFun.coeFn_add _ _).symm
  map_smul' c z := by
    have he : ∀ i, values S (c • z) i =ᵐ[(patch S i).μ] (c • values S z) i :=
      fun i => AEEqFun.coeFn_smul c (z i)
    apply AEEqFun.ext
    refine (classOf_ae S rank hg _).trans ((transfer_congr S rank hg he).trans ?_)
    rw [map_smul]
    exact ((classOf_ae S rank hg z).symm.const_smul c).trans (AEEqFun.coeFn_smul _ _).symm

theorem transferClasses_repr {z : Inputs S} {q : Index S → X → ℝ}
    (he : ∀ i, values S z i =ᵐ[(patch S i).μ] q i) :
    ⇑(transferClasses S rank hg z) =ᵐ[volumeMeasure hg] transfer S rank q :=
  (classOf_ae S rank hg _).trans (transfer_congr S rank hg he)

theorem transferClasses_agrees {z : Inputs S} {q : Index S → X → ℝ}
    (he : ∀ i, values S z i =ᵐ[(patch S i).μ] q i) (hc : Compatible S q) (i : Index S) :
    ⇑(transferClasses S rank hg z) ∘ (label S i).symm =ᵐ[(patch S i).μ] q i := by
  have hh := transferClasses_repr S rank hg he
  refine EventuallyEq.trans ?_ (transfer_agrees S rank hc i)
  exact ((chart_ae hg (label_atlas S i)).mp (ae_restrict_of_ae hh)).filter_mono
    (ae_mono (Measure.restrict_mono_set _ (working_target S i)))

end Curvature.Graph.Labels
