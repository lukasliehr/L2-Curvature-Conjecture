import Curvature.Graph.ExactH.Smooth
import Curvature.Graph.ExactH.Weak.Coefficients

/-!
# The local L³ mean curvature of a C¹ graph

For step 3 of `st:graph-a:exact-H`, evaluate the affine formula at
the classical first jet and the representative of the weak Hessian.
Spacelikeness gives the continuity of the inverse induced metric and
of the future normal along this first jet.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)
open Green (LocalLp)

variable {Ω : Opens X} {p : ℝ≥0∞} {f : X → ℝ} {A A' : X → Slope} {H H' : X → Hess}
    {O : Set Einstein.X} {V : Set Param} {G : MetricField} {Z : WaveMap}

variable (hG : Chart.IsMetricOn G O) (ho : IsOpen V) (hZ : ContDiffOn ℝ ∞ Z V)
    (hm : MapsTo Z V O)
    (ht : ∀ z ∈ V, G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hf : ContDiffOn ℝ 1 f Ω)
    (hgraph : ∀ x ∈ Ω, (f x,x) ∈ V)
    (hpos : ∀ x ∈ Ω, (induced G Z (f x,x) (fderiv ℝ f x)).PosDef)
include hG ho hZ hm ht hf hgraph hpos

theorem jetMean_local (hw : WeakTwo Ω p f A H) :
    LocalLp volume Ω p (weakMean G Z f H) := by
  let c := fun x => ((f x,x),fderiv ℝ f x)
  have hc : ContinuousOn c Ω :=
    (hf.continuousOn.prodMk continuousOn_id).prodMk
      (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hn : ContinuousOn (fun x => normal G Z (f x,x) (fderiv ℝ f x)) Ω := by
    intro x hx
    exact (normal_smooth hG ho hZ hm ht (hgraph x hx) (hpos x hx)).continuousAt
      |>.comp_continuousWithinAt (f := c) (hc x hx)
  have hi : ContinuousOn (fun x => (induced G Z (f x,x) (fderiv ℝ f x))⁻¹) Ω := by
    intro x hx
    exact (inverse_smooth hG ho hZ hm (hgraph x hx) (hpos x hx)).continuousAt
      |>.comp_continuousWithinAt (f := c) (hc x hx)
  obtain ⟨hl,hr⟩ := jetMean_coefficients hG ho hZ hm hf hgraph hn hi
  exact hw.affine_local (fun x => jetMean G Z (f x,x) (fderiv ℝ f x))
    (fun i j x => principalCoeff G Z (f x,x) (fderiv ℝ f x) i j) hl hr
    (fun _ _ => jetMean_affine _ _ _ _)

theorem jetMean_local_canonical (hw : LocalW2 Ω 3 f) :
    LocalLp volume Ω 3 (weakMean G Z f (second Ω f)) ∧
    ∀ {A : X → Slope} {H : X → Hess}, WeakTwo Ω 3 f A H →
      weakMean G Z f (second Ω f) =ᵐ[volume.restrict (Ω : Set X)] weakMean G Z f H :=
  ⟨jetMean_local hG ho hZ hm ht hf hgraph hpos hw.weakTwo,
    fun h => jetMean_congr G Z hw.weakTwo h⟩

end Curvature.Graph
