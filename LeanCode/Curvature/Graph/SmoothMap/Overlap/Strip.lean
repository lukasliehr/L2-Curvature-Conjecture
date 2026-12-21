import Curvature.Graph.SmoothMap.Overlap.Invariant
import Curvature.Graph.FirstJets.Pointwise

/-!
# Changes of label inside the common strip

The two ambient charts are compared through the actual product
chart transition. No smooth extension of the input Hessians is needed.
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

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open NormalFoliation (box box_source box_target box_atlas)
open Strip (metric path)
open Labels (label)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i j : Strip.Index Z) {x : X}

theorem strip_invariant {t : ℝ} (ht : t ∈ Strip.times Z)
    (hx : x ∈ Labels.extended Z.selection i)
    (hy : label Z.selection j ((label Z.selection i).symm x) ∈ Labels.extended Z.selection j)
    (hu : (label Z.selection i).symm x ∈ (label Z.selection j).source)
    {p q : Slope} {Q R : Hess}
    (hp : ‖p‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    (hq : ‖q‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    (h₁ : ∀ u, p u = q (fderiv ℝ ((label Z.selection i).symm.trans (label Z.selection j)) x u))
    (h₂ : ∀ u v, let T := (label Z.selection i).symm.trans (label Z.selection j)
      Q u v = R (fderiv ℝ T x u) (fderiv ℝ T x v) + q (fderiv ℝ (fderiv ℝ T) x u v)) :
    jetMean (metric O α i) (path O α i) (t,x) p Q =
      jetMean (metric O α j) (path O α j)
        (t,label Z.selection j ((label Z.selection i).symm x)) q R := by
  let c := label Z.selection i
  let d := label Z.selection j
  let T := c.symm.trans d
  let b := box Z.params.origin c
  let e := box Z.params.origin d
  let f := e ∘ b.symm
  let z := (t,x)
  have hc := Labels.label_atlas Z.selection i
  have hd := Labels.label_atlas Z.selection j
  have hT : x ∈ T.source := ⟨Labels.extended_target Z.selection i hx,hu⟩
  have hP := (O.collar α).d.smooth.chart_pullback (box_atlas Z.params.origin hc)
    (box_atlas Z.params.origin hd)
  have hz : z ∈ b.target ∩ b.symm ⁻¹' e.source := by
    refine ⟨(box_target Z.params.origin c).symm.subset ⟨Strip.time_mem Z ht,hT.1⟩,?_⟩
    exact (box_source Z.params.origin d).symm.subset ⟨mem_univ _,hu⟩
  have he : f =ᶠ[𝓝 z] fun w => (w.1,T w.2) := by
    filter_upwards [b.open_target.eventually_mem hz.1] with w hw
    have hh := congrArg Prod.fst (b.right_inv hw)
    exact Prod.ext hh rfl
  have he' : f z = (t,T x) := he.eq_of_nhds
  have hI := (Weighted.Elliptic.Operator.pullback (P.metric α) hc hd).invertible hT
  have hh := Overlap.invariant (f := f) (p := p) (q := q) (Q := Q) (R := R)
    hP hz he (Weighted.Elliptic.transition hc hd) hT hI h₁ h₂
    (FirstJets.pullback O α i) (FirstJets.mem_domain i ht hx) (FirstJets.pullback O α j)
  change jetMean _ _ z _ _ = jetMean _ _ (t,T x) _ _
  rw [← he']
  apply hh
  · rw [he']
    exact FirstJets.mem_domain j ht hy
  · exact FirstJets.time_negative O α i ht hx
  · rw [he']
    exact FirstJets.time_negative O α j ht hy
  · exact FirstJets.induced_pos O α i ht hx hp
  · rw [he']
    exact FirstJets.induced_pos O α j ht hy hq

end Curvature.Graph.SmoothMap
