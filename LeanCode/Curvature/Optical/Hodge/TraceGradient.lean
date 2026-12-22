import Curvature.Optical.Hodge.TraceGradient.Transport

/-!
# Transport of the trace gradient

Lemma `st:hodge:trace-gradient`. Combine the derivative of the
Raychaudhuri equation with the time connection on covectors. The
contraction with the spatial derivative of n h leaves the derivative
direction as the single free index. The equality holds for all
test vectors on each transported section, including both caps.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (SlabField)
open Tensor (oneFormEquiv metricPair)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X}

local notation "C" => ClosedData.cylinder 0 s X

def traceCoefficient : SlabField 0 2 := fun y =>
  G.h y + (3 * G.τ y / 2 + G.defect y) • G.metric y

theorem traceCoefficient_apply (z : ℝ × X) (v w : X) :
    bilinear (G.traceCoefficient z) v w = bilinear (G.χ z) v w +
      (G.τ z + G.defect z) * G.γ z v w := by
  have he : bilinear (G.traceCoefficient z) v w =
      bilinear (G.h z) v w + (3 * G.τ z / 2 + G.defect z) * bilinear (G.metric z) v w := by
    simp only [traceCoefficient,bilinear_apply,value,map_add,map_smul,smul_eq_mul]
  rw [he,G.h_apply,G.metric_apply]
  ring

theorem traceCoefficient_action (hz : z ∈ C) (v : X) :
    G.n z * oneFormEquiv X (G.dot G.traceCoefficient G.w z) v =
      oneFormEquiv X (G.w z) (G.A z v) +
        G.n z * (G.τ z + G.defect z) * oneFormEquiv X (G.w z) v := by
  obtain ⟨e,he⟩ := G.ortho hz
  have hw (u : X) : oneFormEquiv X (G.w z) u =
      ∑ i, G.γ z u (e i) * oneFormEquiv X (G.w z) (e i) := by
    conv_lhs => rw [← e.sum_repr u]
    simp only [map_sum,map_smul,smul_eq_mul,← he.coord]
    rfl
  rw [G.dot_eq hz he,hw (G.A z v),hw v,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [G.traceCoefficient_apply,A,G.P.A_apply (G.on_face hz),G.P.K_apply,χ,G.P.χ_apply]
  ring

theorem trace_gradient (hz : z ∈ C) (v : X) :
    oneFormEquiv X (G.Dt G.w z) v =
      -G.n z * oneFormEquiv X (G.dot G.traceCoefficient G.w z) v -
      2 * metricPair (G.flat z) 0 2 (G.h z) (G.spatial G.weighted hz.1 z.2 v) -
      G.τ z * oneFormEquiv X (dP (G.n * G.defect) z) v +
      (G.length G.h z ^ 2 - G.τ z ^ 2 / 2) * oneFormEquiv X (dP G.n z) v := by
  rw [G.Dt_w hz,G.derivative_trace_time hz,neg_mul (G.n z)
    (oneFormEquiv X (G.dot G.traceCoefficient G.w z) v),G.traceCoefficient_action hz]
  ring

end Curvature.Optical.Hodge.Geometry
