import Curvature.Initial.GraphExtension.Core

/-!
# Scalar curvature of a smooth family of plane metrics

Differentiate the joint field in the plane directions before
forming the Christoffel symbols and the curvature. This preserves
smoothness in both the leaf label and the horizontal coordinates.
-/

open Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension.Leaf
open Curvature.Chart
open Parabolic.Graph (Label Plane strip)

variable {J : Set ℝ} (ho : IsOpen J)

theorem spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Label → E} (ho : IsOpen J) (hf : ContDiffOn ℝ ∞ F (strip J)) :
    ContDiffOn ℝ ∞ (fun w => fderiv ℝ (fun y => F (w.1,y)) w.2) (strip J) := by
  have hU : IsOpen (strip J) := ho.prod isOpen_univ
  have hd := hf.fderiv_of_isOpen hU (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  refine (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ Plane))).congr ?_
  intro w hw
  have hh := (hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  exact (hh.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).fderiv

variable {F : Label → Form Plane} (hf : ContDiffOn ℝ ∞ F (strip J))
    (hi : ∀ w ∈ strip J, (F w).IsInvertible)

include ho hf hi

theorem inverse : ContDiffOn ℝ ∞ (fun w => (F w).inverse) (strip J) := by
  have hU : IsOpen (strip J) := ho.prod isOpen_univ
  exact hU.contDiffOn_iff.mpr fun w hw =>
    (hi w hw).contDiffAt_map_inverse.comp w (hf.contDiffAt (hU.mem_nhds hw))

abbrev connection (F : Label → Form Plane) (w : Label) :=
  christoffel (fun y => F (w.1,y)) w.2

theorem symbols : ContDiffOn ℝ ∞ (connection F) (strip J) := by
  have hd := spatial ho hf
  let L' : Lin (Lin Plane (Lin Plane (Lin Plane ℝ))) (Lin Plane (Lin Plane (Lin Plane ℝ))) := (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane (Lin Plane ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let L : Lin (Lin Plane (Lin Plane ℝ)) (Lin Plane (Lin Plane ℝ)) := (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffOn ℝ ∞ (fun _ : Label => L) (strip J) := contDiffOn_const
  have ht := L'.contDiff.comp_contDiffOn hd
  have hk : ContDiffOn ℝ ∞ (fun w => koszul (fderiv ℝ (fun y => F (w.1,y)) w.2)) (strip J) :=
    ((hd.add ht).sub (hL.clm_comp ht)).const_smul (1/2:ℝ)
  exact ((ContinuousLinearMap.compL ℝ Plane (Lin Plane ℝ) Plane).contDiff.comp_contDiffOn
    (inverse ho hf hi)).clm_comp hk

theorem curvature :
    ContDiffOn ℝ ∞ (fun w => curvatureOp (fun y => connection F (w.1,y)) w.2) (strip J) := by
  have hs := symbols ho hf hi
  let L : Lin (Lin Plane (Lin Plane Plane)) (Lin (Lin Plane Plane) (Lin Plane (Lin Plane Plane))) := (ContinuousLinearMap.compL ℝ Plane Plane Plane).precompR Plane |>.flip
  have hb := (spatial ho hs).add ((L.contDiff.comp_contDiffOn hs).clm_comp hs)
  exact hb.sub ((flipOp (E := Plane) (F := Lin Plane Plane)).contDiff.comp_contDiffOn hb)

theorem contraction :
    ContDiffOn ℝ ∞ (fun w => ricci (fun y => F (w.1,y)) w.2) (strip J) := by
  have hR := curvature ho hf hi
  have h₁ := (flipOp (E := Plane) (F := Lin Plane Plane)).contDiff.comp_contDiffOn hR
  have h₂ : ContDiffOn ℝ ∞ (fun _ : Label => flipOp (E := Plane) (F := Plane)) (strip J) :=
    contDiffOn_const
  let C : Lin (Lin Plane (Lin Plane Plane)) (Lin Plane ℝ) := ContinuousLinearMap.compL ℝ Plane (Lin Plane Plane) ℝ (traceL (E := Plane))
  have h₃ : ContDiffOn ℝ ∞ (fun _ : Label => C) (strip J) := contDiffOn_const
  exact h₃.clm_comp (h₂.clm_comp h₁)

theorem scalar :
    ContDiffOn ℝ ∞ (fun w => scalarCurvature (fun y => F (w.1,y)) w.2) (strip J) :=
  (traceL (E := Plane)).contDiff.comp_contDiffOn
    ((inverse ho hf hi).clm_comp (contraction ho hf hi))

end Curvature.Initial.GraphExtension.Leaf
