import Curvature.Graph.SmoothMap.Overlap.Trace
import Curvature.Graph.SmoothMap.Overlap.Product

/-!
# Pointwise compatibility of the geometric expression

This argument applies to two independent wave charts. The
relationship between the labels is needed only to second order.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.SmoothMap

open Sobolev (axis)
open NormalFoliation (time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)

open Jacobi


namespace Overlap

variable {F F' : Param → Chart.Form Param} {W U D V V' : Set Param} {f : Param → Param}
    {G G' : MetricField} {Z Z' : WaveMap} {O O' : Set Einstein.X}
    {z : Param} {p q : Slope} {Q R : Hess} {T : OpenPartialHomeomorph X X}

theorem invariant (P : Chart.MetricPullbackOn f F F' W U D) (hz : z ∈ W)
    (h : f =ᶠ[𝓝 z] fun w => (w.1,T w.2))
    (hT : ContDiffOn ℝ ∞ T T.source) (hx : z.2 ∈ T.source)
    (hi : (fderiv ℝ T z.2).IsInvertible)
    (h₁ : ∀ u, p u = q (fderiv ℝ T z.2 u))
    (h₂ : ∀ u v, Q u v = R (fderiv ℝ T z.2 u) (fderiv ℝ T z.2 v) +
      q (fderiv ℝ (fderiv ℝ T) z.2 u v))
    (A : Chart.MetricPullbackOn Z F G V V O) (ha : z ∈ V)
    (B : Chart.MetricPullbackOn Z' F' G' V' V' O') (hb : f z ∈ V')
    (ht : G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (ht' : G' (Z' (f z)) (timeVector Z' (f z)) (timeVector Z' (f z)) < 0)
    (hp : (induced G Z z p).PosDef) (hq : (induced G' Z' (f z) q).PosDef) :
    jetMean G Z z p Q = jetMean G' Z' (f z) q R := by
  have hd := product_first h ((hT.contDiffAt (T.open_source.mem_nhds hx)).differentiableAt
    (by simp))
  have he (u) : row p u = row q (fderiv ℝ f z u) := by
    rw [hd,row_apply,row_apply,h₁]
  have hm := (normalized A ha ht hp).unique (P.source.invertible _ (P.subset hz))
    (Normalized.pull P hz he (normalized B hb ht' hq))
  rw [contraction_formula A ha hp,contraction_formula B hb hq,hm]
  apply congrArg (_ * ·)
  obtain ⟨L,hL⟩ := hi
  have hc : ∀ u, L u = fderiv ℝ T z.2 u := DFunLike.congr_fun hL
  rw [induced_eq B hb] at hq
  apply contraction_invariant P hz hq L _ he
  · intro u v
    rw [h₂,product_second h ((P.contDiffAt_fderiv hz).differentiableAt (by simp)) hT hx,
      row_apply,hc,hc]
    simp [lift_apply]
  · intro u
    rw [hd,lift_apply,lift_apply,h₁,hc]

end Overlap
end Curvature.Graph.SmoothMap
