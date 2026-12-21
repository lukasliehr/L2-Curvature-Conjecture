import Curvature.Graph.Intrinsic.Bounds.Second
import Curvature.Graph.Intrinsic.Bounds.Polynomial

/-!
# Smooth arrays on the working patches

In `st:a15-induced:persistence`, the ambient jet is a smooth
field evaluated along the graph. The second form has the
classical expression in the projected unit normal.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (metric matrix path maximum)
open Labels (patch working extended)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type*} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z)

open CoefficientFormula (timelike timelike_open classicalEntry)
variable {f : X → ℝ}

theorem ambient_smooth (hf : ContDiffOn ℝ ∞ f (working Z.selection i))
    (ht : ∀ x ∈ working Z.selection i, f x ∈ Strip.times Z) (j : ℕ) :
    ContDiffOn ℝ ∞ (ambient O α i f j) (working Z.selection i) := by
  apply (contDiffOn_piLp 2).mpr
  intro a
  exact ((TensorJets.component j a).smooth (FirstJets.metric_on O α i)).comp
    ((Strip.path_smooth O α i).comp (hf.prodMk contDiffOn_id)
      (fun x hx => ⟨Strip.time_flow Z (ht x hx),trivial⟩))
    (fun x hx => Strip.path_mem O α i (ht x hx) x)

private theorem classical_smooth {Ω : Weighted.Region} {G : MetricField} {F : WaveMap}
    {U : Set Einstein.X} {V : Set Param} (hG : Chart.IsMetricOn G U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ ∞ F V) (hm : MapsTo F V U)
    (ht : ∀ z ∈ V, G (F z) (timeVector F z) (timeVector F z) < 0)
    (hf : ContDiffOn ℝ ∞ f Ω) (hgraph : ∀ y ∈ Ω, (f y,y) ∈ V)
    (hpos : ∀ y ∈ Ω, (induced G F (f y,y) (fderiv ℝ f y)).PosDef) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => classicalEntry G F f x a b) Ω := by
  let c (x : X) := ((f x,x),fderiv ℝ f x)
  let n (x : X) := normal G F (f x,x) (fderiv ℝ f x)
  let e (i : Fin 3) (x : X) := tangent F (f x,x) (fderiv ℝ f x) i
  have hc : ContDiffOn ℝ ∞ c Ω := (hf.prodMk contDiffOn_id).prodMk
    (hf.fderiv_of_isOpen Ω.isOpen (by simp))
  have hn : ContDiffOn ℝ ∞ n Ω := fun x hx =>
    (normal_smooth hG hV hF hm ht (hgraph x hx) (hpos x hx)).contDiffWithinAt.comp
      (f := c) x (hc x hx) (mapsTo_univ _ _)
  have he (i) : ContDiffOn ℝ ∞ (e i) Ω := fun x hx =>
    (tangent_smooth (p := fderiv ℝ f x) hV hF (hgraph x hx) i).contDiffWithinAt.comp
      (f := c) x (hc x hx) (mapsTo_univ _ _)
  have hh : ContDiffOn ℝ ∞ (fun x => F (f x,x)) Ω :=
    hF.comp (hf.prodMk contDiffOn_id) hgraph
  have hu : MapsTo (fun x => F (f x,x)) (Ω : Set X) U := fun _ hx => hm (hgraph _ hx)
  have hD := (hn.fderiv_of_isOpen Ω.isOpen (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := axis a))
  have hΓ := ((hG.smooth_christoffel.comp hh hu).clm_apply (he a)).clm_apply hn
  exact (((hG.smooth.comp hh hu).clm_apply (hD.add hΓ)).clm_apply (he b)).neg

theorem second_smooth (hf : ContDiffOn ℝ ∞ f (working Z.selection i))
    (ht : ∀ x ∈ working Z.selection i, f x ∈ Strip.times Z)
    (hp : ∀ x ∈ working Z.selection i, ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a) :
    ContDiffOn ℝ ∞ (second O α i f) (working Z.selection i) := by
  have hs := Labels.working_sub Z.selection i
  apply (contDiffOn_piLp 2).mpr
  rintro ⟨a,b⟩
  refine (classical_smooth (FirstJets.metric_on O α i) (timelike_open O α i)
    ((Strip.path_smooth O α i).mono fun _ hz => hz.1)
    (fun z hz => FirstJets.path_mem_open O α i hz.1.1 z.2)
    (fun _ hz => hz.2) hf
    (fun y hy => ⟨⟨Strip.time_flow Z (ht y hy),trivial⟩,
      FirstJets.time_negative O α i (ht y hy) (hs hy)⟩)
    (fun y hy => FirstJets.induced_pos O α i (ht y hy) (hs hy) (hp y hy)) a b).congr ?_
  exact fun _ hx => second_entry O α i
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) ht hp hx a b

end Curvature.Graph.Intrinsic
