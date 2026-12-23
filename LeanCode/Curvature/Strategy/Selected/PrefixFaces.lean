import Curvature.Strategy.Provisional.Ordinary.ScalarFaces
import Curvature.Strategy.Selected.Phases
import Curvature.Strategy.Selected.PrefixMap

/-!
# The signed faces of a prefix in the labels of the full slab

For `st:fd152-4:scalar`. The signed phases of a slab, restricted to `[0,r]` and read in the labels
of the full slab, are the phases of the cut label product. The normal product maps the measure
`n dt dA_t` of a level in the labels to the one of the restricted slab. The length of the section
gradient of a scalar is the same in the two descriptions.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Curvature.Optical.Slab ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy

open Angular (Space Sphere)
open Bel (ChartPoint)
open Optical
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Provisional (slab_subset gradField bulkNorm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4
local notation "E₃" => Harmonic.X
local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A" => Optical.NormalizedPhase.Interval.model

universe u

namespace Phases

variable {S : Slab.{u}} (P : Phases S) (Ψ : E₃ ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) {r : ℝ}
    (hr : r ∈ Ioc 0 S.τ) (σ : Optical.NormalData.Sign) (θ : Sphere)

/-- The restricted phase in the labels of the full slab. -/
theorem prefix_phase {z : ChartPoint} (hz : z ∈ Lapse.slab r) :
    (P.restrict hr.1 hr.2).u σ (S.prefixMap Ψ hr z,θ) = (P.inLabels Ψ).phase σ θ z :=
  congrArg (fun p => P.u σ (p,θ)) (S.prefixMap_inc Ψ hr hz)

omit P in
private theorem clock_pull : cutClock (Provisional.cut (S.framed Ψ) hr).times =
    (S.initial hr).t ∘ S.prefixMap Ψ hr ∘ incl := funext fun q => by
  have hz : incl q ∈ Lapse.slab r := ⟨q.1.property,mem_univ _⟩
  exact (S.prefixMap_time Ψ hr hz).symm

private theorem phase_pull :
    Coarea.oriented σ.val (((P.inLabels Ψ).cut hr).phase σ θ ∘
      (incl : (Provisional.cut (S.framed Ψ) hr).times × E₃ → ChartPoint)) =
    Coarea.oriented σ.val (fun p => (P.restrict hr.1 hr.2).u σ (p,θ)) ∘ S.prefixMap Ψ hr ∘ incl :=
  funext fun q => by
    have hz : incl q ∈ Lapse.slab r := ⟨q.1.property,mem_univ _⟩
    exact congrArg (-σ.val * ·) (P.prefix_phase Ψ hr σ θ hz).symm

/-- The normal product maps the measure of a level in the labels to the one of the prefix. -/
theorem prefix_face (c : ℝ) : (((P.inLabels Ψ).cut hr).face σ θ c).map (S.prefixMap Ψ hr ∘ incl) =
    ((P.restrict hr.1 hr.2).signed σ θ).face c := by
  let S' := S.initial hr
  let Φ : (Provisional.cut (S.framed Ψ) hr).times × E₃ → S'.M := S.prefixMap Ψ hr ∘ incl
  have hK : (Provisional.cut (S.framed Ψ) hr).times.carrier ⊆ S'.J.carrier := le_rfl
  have hp := S.prefixMap_product Ψ hr
  have H : ∀ (G : BilinearField A ((Provisional.cut (S.framed Ψ) hr).times × Space))
      (τ w : (Provisional.cut (S.framed Ψ) hr).times × Space → ℝ)
      (n' : Coarea.NullSetting (V := Space) A G (Provisional.cut (S.framed Ψ) hr).times
        τ (fun _ => Space) slice w),
      G = inducedField A A₄ Φ S'.g → τ = S'.t ∘ Φ →
      w = Coarea.oriented σ.val (fun p => (P.restrict hr.1 hr.2).u σ (p,θ)) ∘ Φ →
      ((n'.nuL (-σ.val * c)).map Subtype.val).map Φ =
        ((P.restrict hr.1 hr.2).signed σ θ).face c := by
    rintro _ _ _ n' rfl rfl rfl
    refine ((S.prefixMap_etale Ψ hr).level_measure ((P.restrict hr.1 hr.2).signed σ θ).null n'
      hp.embedding hK (fun p _ => ?_) _).trans ?_
    · obtain ⟨q,hq⟩ := hp.onto p
      exact ⟨q,hq⟩
    · refine Measure.restrict_eq_self_of_ae_mem (.of_forall fun p => ?_)
      exact S'.maximal.values p
  exact H _ _ _ (((P.inLabels Ψ).cut hr).signed σ θ).null (S.prefixMap_field Ψ hr)
    (clock_pull Ψ hr) (P.phase_pull Ψ hr σ θ)

/-- The length of the section gradient of a scalar in the two descriptions. -/
theorem prefix_angular {ψ : (S.initial hr).M → ℝ} (hψ : SmoothScalar A₄ ψ)
    (q : (Provisional.cut (S.framed Ψ) hr).times × E₃) :
    (((P.inLabels Ψ).cut hr).signed σ θ).null.angularLength (ψ ∘ S.prefixMap Ψ hr ∘ incl) q =
      ((P.restrict hr.1 hr.2).signed σ θ).null.angularLength ψ (S.prefixMap Ψ hr (incl q)) := by
  let S' := S.initial hr
  let Φ : (Provisional.cut (S.framed Ψ) hr).times × E₃ → S'.M := S.prefixMap Ψ hr ∘ incl
  have H : ∀ (G : BilinearField A ((Provisional.cut (S.framed Ψ) hr).times × Space))
      (τ w : (Provisional.cut (S.framed Ψ) hr).times × Space → ℝ)
      (n' : Coarea.NullSetting (V := Space) A G (Provisional.cut (S.framed Ψ) hr).times
        τ (fun _ => Space) slice w),
      G = inducedField A A₄ Φ S'.g → τ = S'.t ∘ Φ →
      w = Coarea.oriented σ.val (fun p => (P.restrict hr.1 hr.2).u σ (p,θ)) ∘ Φ →
      n'.angularLength (ψ ∘ Φ) q =
        ((P.restrict hr.1 hr.2).signed σ θ).null.angularLength ψ (Φ q) := by
    rintro _ _ _ n' rfl rfl rfl
    exact (S.prefixMap_etale Ψ hr).null_angularLength
      ((P.restrict hr.1 hr.2).signed σ θ).null n' q hψ
  exact H _ _ _ (((P.inLabels Ψ).cut hr).signed σ θ).null (S.prefixMap_field Ψ hr)
    (clock_pull Ψ hr) (P.phase_pull Ψ hr σ θ)

end Phases
end Curvature.Strategy
