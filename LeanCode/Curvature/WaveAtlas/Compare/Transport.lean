import Curvature.WaveAtlas.Compare.Model

/-!
# Transporting the initial forms in a product model

The pointwise isomorphism constructed in product charts is
exactly the spatial part of the geometric differential. These
identities apply at every time, including time zero.
-/

open Filter Module Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Real Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Compare
open Sobolev (axis)
open Weighted (X)
open Einstein (metric point spacePart Sym)
open NormalFoliation (Block Data box box_atlas)
open Forms (K₂ C₂)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {L J : ℝ} {I : Opens ℝ} {d : Data (E := E) I M} {q : I × M}
    {χ : OpenPartialHomeomorph M E} {s : I} {x : M}
local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

namespace Model
variable (R : Model d L J (s,x)) (hE : finrank ℝ E = 3)

theorem at_point (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source) :
    (R.coordinates hE s hχ hx).F (s.val,χ x) = R.Y (s,x) := by
  have hp : (s,x) ∈ (box s χ).source := by rw [NormalFoliation.box_source]; exact ⟨trivial,hx⟩
  exact congrArg R.Y ((box s χ).left_inv hp)

theorem frame_apply (hχ : χ ∈ maximalAtlas S ∞ M) (hx : x ∈ χ.source)
    (u : TangentSpace S x) :
    (R.coordinates hE s hχ hx).frame hχ hx u =
      spacePart (mvfderiv A R.Y (s,x) (0,u)) := by
  let c := box s χ
  let C := R.coordinates hE s hχ hx
  have hp : (s,x) ∈ c.source := by rw [show c = _ from rfl,NormalFoliation.box_source]; exact ⟨trivial,hx⟩
  have he : C.F ∘ c =ᶠ[𝓝 (s,x)] R.Y := by
    filter_upwards [c.open_source.mem_nhds hp] with p hp'
    exact congrArg R.Y (c.left_inv hp')
  have hf : MDifferentiableAt A D₄ C.F (c (s,x)) :=
    ((C.iso.contDiffAt C.mem).differentiableAt (by simp)).mdifferentiableAt
  have hc := (contMDiffAt_of_mem_maximalAtlas (box_atlas s hχ) hp).mdifferentiableAt (by simp)
  have hh := mfderiv_comp_apply (s,x) hf hc (0,u)
  rw [he.mfderiv_eq (I := A) (I' := D₄),mfderiv_eq_fderiv] at hh
  have hv : mfderiv A A c (s,x) (0,u) =
      NormalFoliation.space (Atlas.differential hχ hx u) :=
    NormalFoliation.box_deriv s hχ hp (0,u)
  rw [hv] at hh
  exact (congrArg spacePart hh).symm

include hE

theorem h_map (u v : TangentSpace S x) :
    d.h s x u v = Forms.h R.G (R.Y (s,x))
      (spacePart (mvfderiv A R.Y (s,x) (0,u))) (spacePart (mvfderiv A R.Y (s,x) (0,v))) := by
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx := mem_chart_source E x
  have H := (R.coordinates hE s hc hx).h_frame hc hx u v
  rw [R.at_point hE hc hx,R.frame_apply hE hc hx,R.frame_apply hE hc hx] at H
  exact H

theorem k_map (u v : TangentSpace S x) :
    d.second s x u v = Forms.k R.G (R.Y (s,x))
      (spacePart (mvfderiv A R.Y (s,x) (0,u))) (spacePart (mvfderiv A R.Y (s,x) (0,v))) := by
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx := mem_chart_source E x
  have H := (R.coordinates hE s hc hx).k_frame hc hx u v
  rw [R.at_point hE hc hx,R.frame_apply hE hc hx,R.frame_apply hE hc hx] at H
  exact H

theorem lapse_eq :
    d.n (s.val,x) = Einstein.NormalFlow.lapse R.G (R.Y (s,x)) := by
  let χ := chartAt E x
  have hc : χ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas x
  have hx := mem_chart_source E x
  have H := (R.coordinates hE s hc hx).lapse_eq (d.block s hc)
    (show (s.val,χ x) ∈ (I : Set ℝ) ×ˢ χ.target from ⟨s.property,χ.map_source hx⟩)
  rw [R.at_point hE hc hx] at H
  change d.n (s.val,χ.symm (χ x)) = _ at H
  rw [χ.left_inv hx] at H
  exact H

end Model
end Curvature.WaveAtlas.Compare
