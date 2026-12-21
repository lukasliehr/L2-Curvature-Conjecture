import Curvature.Regional.Balance.Tensor
import Curvature.Regional.Balance.Phase.Basic

/-!
# Optical density in the original observer norm

At every point of the chart the last-slot contraction used by the
cut theorem has the same norm as the first-slot contraction used in
the regional supremum. Both use all ordered triples of ambient slots.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool}

namespace Chart
variable {R : UnitSlab terminal} {B : Region} (A : Chart R B) {z : ChartPoint}

theorem flux_density (P : UnitPhase R) (θ : Sphere) (hz : z ∈ B.O) :
    B.insertNormSq (A.phase P θ).L z =
      faceLength P (R.C.metric.jetTensor 0) θ (A.Y z) ^ 2 := by
  letI := tangent_finite L (A.Y z)
  have he := insertion_eq (frame R (A.Y z)) R.C.metric (curvature_weyl R (A.Y z))
    (P.L θ (A.Y z))
  rw [(A.phase P θ).insert_norm_frame (A.adapted hz) (A.adapted_ortho hz) (A.adapted_zero hz)]
  change _ = R.C.metric.observerNorm (normal_unit (R.C.timelike (A.Y z)))
    (Tensor.insert 0 (P.L θ (A.Y z)) (R.C.metric.jetTensor 0 (A.Y z))) ^ 2
  rw [← he,R.C.metric.observerNorm_sq,R.C.metric.observerSquared_ortho _
    (R.C.orthonormal (A.Y z)) (R.C.first (A.Y z))]
  simp only [Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have h : Fin.cons i (Fin.cons j (Fin.cons k (Fin.elim0 : Fin 0 → Slot))) =
      (![i,j,k] : Fin 3 → Slot) := by funext l; fin_cases l <;> rfl
  rw [h,Tensor.components_eq_evaluate,Tensor.components_eq_evaluate,
    ← Tensor.covariant_apply,← Tensor.covariant_apply]
  have hb (b : Basis Slot ℝ ChartPoint) :
      b ∘ ![i,j,k] = ![b i,b j,b k] := by funext a; fin_cases a <;> rfl
  have hc : R.C.frame (A.Y z) ∘ ![i,j,k] =
      ![R.C.e i (A.Y z),R.C.e j (A.Y z),R.C.e k (A.Y z)] := by
    funext a; fin_cases a <;> rfl
  rw [hb,hc,Bel.insertLast_apply,Bel.insertLast_apply,A.curvature hz,
    A.adapted_push hz,A.adapted_push hz,A.adapted_push hz,A.phase_push P θ hz]

end Chart
end Curvature.Regional.Balance
