import Curvature.Initial.HorizontalDerivatives.Tangent
import Curvature.Initial.HorizontalDerivatives.Weak

/-!
# Extension from compact tangent tests

The completed tangent space is exactly the range of the bounded
lift from two horizontal components. Consequently its compact
smooth tests are dense even without taking their linear span.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open HorizontalCalculus (Mult Scalar row_eq total total_nonneg)
open ForcedStrip.Leaf (Charts Acts)
open Horizontal.FourierDerivative (derivative part)
open IncomingMultipliers (embed)

open ForcedStrip.Leaf (tangentSpace tests Core dense_core)
variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)

variable {b : ℝ} (hb : |b| ≤ 3/2)

include h hb

theorem tangent_iff (z : Row (Fin 3) b) :
    z ∈ tangentSpace F w s b ↔ ∃ v, liftRow h hb v = z :=
  ⟨fun hz => ⟨_,lift_project h hb hz⟩,by rintro ⟨v,rfl⟩; exact lift_mem h hb v⟩

theorem dense_tests {z : Row (Fin 3) b} (hz : z ∈ tangentSpace F w s b) :
    z ∈ closure (tests F w s b) := by
  obtain ⟨v,rfl⟩ := (tangent_iff h hb z).mp hz
  exact closure_minimal (s := Core (Fin 2) b)
    (t := (liftRow h hb) ⁻¹' closure (tests F w s b))
    (fun _ hx => subset_closure (lift_test h hb hx))
    (isClosed_closure.preimage (liftRow h hb).continuous) (dense_core _ _ v)

theorem tangent_approximation {z : Row (Fin 3) b} (hz : z ∈ tangentSpace F w s b) :
    ∃ V : ℕ → CVec, ∃ U : ℕ → Row (Fin 3) b,
      (∀ n, ForcedStrip.Leaf.TestRow F w s (V n) ∧ Tangent F w s (V n) ∧
        RepresentsC F w s (V n) (U n)) ∧ Tendsto U atTop (𝓝 z) := by
  obtain ⟨U,hU,ht⟩ := mem_closure_iff_seq_limit.mp (dense_tests h hb hz)
  choose V hV using (show ∀ n, ∃ v : CVec, ForcedStrip.Leaf.TestRow F w s v ∧
    Tangent F w s v ∧ RepresentsC F w s v (U n) from hU)
  exact ⟨V,U,hV,ht⟩

theorem tangent_smooth_mem {V : CVec} (hv : SmoothRow F w s V) (ht : Tangent F w s V)
    {z : Row (Fin 3) b} (hz : RepresentsC F w s V z) : z ∈ tangentSpace F w s b :=
  (tangent_iff h hb z).mpr ⟨_,lift_project_smooth h hb hv ht hz⟩

omit hb in
theorem gradient_tangent (ht : b ∈ Icc (-1/2:ℝ) 2) (z : Horizontal b) :
    gradOp h ht z ∈ tangentSpace F w s (b-1) :=
  lift_mem h (gradient_order ht) _

end Curvature.Initial.HorizontalDerivatives
