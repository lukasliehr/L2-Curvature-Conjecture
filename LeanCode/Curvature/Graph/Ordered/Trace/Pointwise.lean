import Curvature.Graph.CoefficientFormula.Generic

/-!
# From a zero weak trace to the classical trace

For `st:a15-graph:ordered`, compare the weak Hessian to the
classical one by test separation. The classical expression is
continuous on the open spatial domain, so a zero class vanishes
at every point of that domain.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Graph.Ordered

open Sobolev (axis)

theorem classical_of_weak {G : MetricField} {F : WaveMap} {U : Set Einstein.X} {V : Set Param}
    {Ω : Weighted.Region} {f : X → ℝ}
    (hG : Chart.IsMetricOn G U) (hV : IsOpen V) (hZ : ContDiffOn ℝ ∞ F V)
    (hm : MapsTo F V U) (ht : ∀ z ∈ V, G (F z) (timeVector F z) (timeVector F z) < 0)
    (hf : ContDiffOn ℝ 2 f Ω) (hgraph : ∀ y ∈ Ω, (f y,y) ∈ V)
    (hpos : ∀ y ∈ Ω, (induced G F (f y,y) (fderiv ℝ f y)).PosDef)
    (he : weakMean G F f (Graph.second Ω f) =ᵐ[Weighted.vol Ω] 0) :
    EqOn (mean G F f) 0 Ω := by
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  have hd : ContDiffOn ℝ 1 D Ω := hf.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have hc : ContinuousOn (weakMean G F f H) Ω := by
    have hh : ContinuousOn H Ω := hd.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
    have hj : ContinuousOn (fun x => ((f x,x),D x,H x)) Ω :=
      (hf.continuousOn.prodMk continuousOn_id).prodMk (hd.continuousOn.prodMk hh)
    exact fun x hx => (jetMean_smooth hG hV hZ hm ht (hgraph x hx)
      (hpos x hx) (H x)).continuousAt.comp_continuousWithinAt
        (f := fun y => ((f y,y),D y,H y)) (hj x hx)
  have hw := (WeakTwo.classical (p := 4) hf).localW2.weakTwo
  have ha := (jetMean_classical_ae G F hw hf).symm.trans he
  have h₀ : EqOn (weakMean G F f H) 0 Ω :=
    Measure.eqOn_of_ae_eq ha hc continuousOn_const (by rw [Ω.isOpen.interior_eq]; exact subset_closure)
  exact fun x hx => (mean_eq_jetMean hG Ω.isOpen hV hZ hm ht hf hgraph hpos hx).trans (h₀ hx)

end Curvature.Graph.Ordered
