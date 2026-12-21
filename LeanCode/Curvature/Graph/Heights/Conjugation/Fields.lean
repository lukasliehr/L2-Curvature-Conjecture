import Curvature.Graph.Heights.Conjugation.Domain

/-!
# Smooth fields on the closed ball

Apply smooth substitution to the inverse derivative, the conjugated
row and first jet, and the smooth coefficients of the differential
equation. The range condition is pointwise on the closed ball.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E →L[ℝ] C(P.K,ℝ)) (J : E →L[ℝ] C(P.K,Slope)) (T : E →L[ℝ] Lp Hess 4 P.μ)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def restrict : (X →ᵇ Z) →L[ℝ] C(P.K,Z) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => f x.val,f.continuous.comp continuous_subtype_val⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm x.val

variable [FiniteDimensional ℝ Z] {W : Set First} {F : Raw → Z}

def field (F : Raw → Z) (z : Params E) : C(P.K,Z) :=
  restrict P (substitute P F (raw P V J z))

theorem field_apply (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F (admissible P W))
    {z : Params E} (hz : z ∈ domain P V J W) (x : P.K) :
    field P V J F z x = F (raw P V J z x) := by
  change substitute P F (raw P V J z) x.val = _
  rw [substitute_apply P (admissible_open P hW) hF hz,retract_fixed]

theorem field_smooth (hW : IsOpen W) (hF : ContDiffOn ℝ ∞ F (admissible P W)) :
    ContDiffOn ℝ ∞ (field P V J F) (domain P V J W) :=
  (restrict P (Z := Z)).contDiff.comp_contDiffOn
    ((substitute_smooth P (admissible_open P hW) hF).comp (raw_smooth P V J).contDiffOn
      (mapsTo_preimage _ _))

theorem inverse_field (hW : IsOpen W) :
    ContDiffOn ℝ ∞ (field P V J (fun r => inverse P r.1.2 r.1.1)) (domain P V J W) :=
  field_smooth P V J hW ((inverse_smooth P).mono inter_subset_left)

theorem row_field (hW : IsOpen W) :
    ContDiffOn ℝ ∞ (field P V J (fun r => row P r.1.2 r.1.1 r.2.2)) (domain P V J W) :=
  field_smooth P V J hW ((row_smooth P).mono inter_subset_left)

theorem coefficient_field (hW : IsOpen W) {C : First → Z} (hC : ContDiffOn ℝ ∞ C W) :
    ContDiffOn ℝ ∞ (field P V J (C ∘ first P)) (domain P V J W) :=
  field_smooth P V J hW (hC.comp ((first_smooth P).mono inter_subset_left) inter_subset_right)

end Curvature.Graph.Heights.Conjugation
