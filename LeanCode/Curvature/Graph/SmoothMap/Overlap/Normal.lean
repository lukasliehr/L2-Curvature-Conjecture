import Curvature.Graph.Jacobi.Product

/-!
# Normalization under changes of product labels

For `st:fd030-3:smooth-map`, two wave charts need not agree at
any ambient point. Pull the normal in each back to the product
and use the normalized dual of the graph conormal.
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

def Normalized (F : Chart.Form Param) (p : Slope) (m : ℝ) : Prop :=
  m < 0 ∧ ∃ v, F v v = -1 ∧ ∀ u, F v u = m * row p u

theorem Normalized.unique {F : Chart.Form Param} {p : Slope} {m n : ℝ}
    (hi : F.IsInvertible) (a : Normalized F p m) (b : Normalized F p n) : m = n := by
  obtain ⟨hm,u,hu,hu'⟩ := a
  obtain ⟨hn,v,hv,hv'⟩ := b
  have he : n • u = m • v := by
    apply hi.injective
    apply ContinuousLinearMap.ext
    intro x
    rw [map_smul,map_smul,smul_apply,smul_apply,hu',hv',smul_eq_mul,smul_eq_mul,mul_left_comm]
  have h : F (n • u) (n • u) = F (m • v) (m • v) := by rw [he]
  simp only [map_smul,smul_apply,smul_eq_mul,hu,hv] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (m+n)*(m-n)=0 by nlinarith)).resolve_left
    (add_neg hm hn).ne)

variable {G : MetricField} {Z : WaveMap} {F : Param → Chart.Form Param}
    {O : Set Einstein.X} {V : Set Param} {z : Param} {p : Slope}

theorem normalized (P : Chart.MetricPullbackOn Z F G V V O) (hz : z ∈ V)
    (ht : G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hp : (induced G Z z p).PosDef) :
    Normalized (F z) p (multiplier G Z z p) := by
  obtain ⟨v,hv⟩ := P.surjective hz (normal G Z z p)
  refine ⟨normal_future P.target (P.mapsTo hz) ht hp,v,?_,fun u => ?_⟩
  · rw [P.metric z hz,hv,normal_unit P.target (P.mapsTo hz) ht hp]
  · rw [P.metric z hz,hv,normal_push P hz hp]

theorem Normalized.pull {F' : Param → Chart.Form Param} {W U D : Set Param} {f : Param → Param}
    {q : Slope} {m : ℝ} (P : Chart.MetricPullbackOn f F F' W U D)
    (hz : z ∈ W) (he : ∀ u, row p u = row q (fderiv ℝ f z u))
    (h : Normalized (F' (f z)) q m) : Normalized (F z) p m := by
  obtain ⟨hm,v,hv,h⟩ := h
  obtain ⟨w,rfl⟩ := P.surjective hz v
  refine ⟨hm,w,?_,fun u => ?_⟩
  · rw [P.metric z hz,hv]
  · rw [P.metric z hz,he,h]

end Overlap
end Curvature.Graph.SmoothMap
