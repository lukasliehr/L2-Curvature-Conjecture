import Curvature.Initial.GraphExtension.Decay.Operations
import Curvature.Initial.GraphExtension.Smooth.Curvature

/-!
# Rapid decay of half the scalar curvature

We use the full two-dimensional Levi-Civita connection and trace
formula. Spatial differentiation is restriction of the label
differential. Its use twice accounts for the two derivatives of
the induced metric, with no loss of time derivatives at a face.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension.Decay
set_option synthInstance.maxSize 512
open Parabolic.Graph (Label Plane)
open Curvature.Chart (Lin Form christoffel koszul curvatureOp ricci scalarCurvature flipOp traceL)
open Leaf (connection)

variable {b : ℝ}

theorem Fast.spatial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Label → V} {x : V} (h : Fast b f x) :
    Fast b (fun w => fderiv ℝ (fun y => f (w.1,y)) w.2) 0 := by
  have hh := h.differential.clm_comp (Fast.const (ContinuousLinearMap.inr ℝ ℝ Plane))
  refine hh.congr (h.base.smooth.mono fun w hw => ?_)
  filter_upwards [hw.eventually (by simp)] with z hz
  exact ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv

variable {F : Label → Form Plane} {g₀ : Form Plane}
    (h : Fast b F g₀) (hi : g₀.IsInvertible)
include h hi

theorem inverse : Fast b (fun w => (F w).inverse) g₀.inverse :=
  h.map hi.contDiffAt_map_inverse

theorem symbols : Fast b (connection F) 0 := by
  let L' := flipOp (E := Plane) (F := Lin Plane ℝ)
  let L := flipOp (E := Plane) (F := ℝ)
  have hd := h.spatial
  have ht := hd.linear L'
  have hk : Fast b (fun w => koszul (fderiv ℝ (fun y => F (w.1,y)) w.2)) 0 := by
    have hh := (Fast.const (1/2:ℝ)).smul
      ((hd.add ht).sub ((Fast.const L).clm_comp ht))
    simp only [map_zero,add_zero,ContinuousLinearMap.comp_zero,sub_zero,smul_zero] at hh
    exact hh
  have hh := ((inverse h hi).linear (ContinuousLinearMap.compL ℝ Plane (Lin Plane ℝ) Plane)).clm_comp hk
  rw [ContinuousLinearMap.comp_zero] at hh
  exact hh

theorem curvature :
    Fast b (fun w => curvatureOp (fun y => connection F (w.1,y)) w.2) 0 := by
  have hs := symbols h hi
  let L : Lin (Lin Plane (Lin Plane Plane)) (Lin (Lin Plane Plane)
      (Lin Plane (Lin Plane Plane))) :=
    (ContinuousLinearMap.compL ℝ Plane Plane Plane).precompR Plane |>.flip
  have hb := hs.spatial.add ((hs.linear L).clm_comp hs)
  have hh := hb.sub (hb.linear (flipOp (E := Plane) (F := Lin Plane Plane)))
  simp only [map_zero,ContinuousLinearMap.comp_zero,add_zero,sub_zero] at hh
  exact hh

theorem contraction :
    Fast b (fun w => ricci (fun y => F (w.1,y)) w.2) 0 := by
  let C : Lin (Lin Plane (Lin Plane Plane)) (Lin Plane ℝ) := ContinuousLinearMap.compL ℝ Plane (Lin Plane Plane) ℝ (traceL (E := Plane))
  have h₁ := (curvature h hi).linear (flipOp (E := Plane) (F := Lin Plane Plane))
  have hh := (Fast.const C).clm_comp
    ((Fast.const (flipOp (E := Plane) (F := Plane))).clm_comp h₁)
  simp only [map_zero,ContinuousLinearMap.comp_zero] at hh
  exact hh

theorem scalar :
    Fast b (fun w => (1/2:ℝ) * scalarCurvature (fun y => F (w.1,y)) w.2) 0 := by
  have hh := (Fast.const (1/2:ℝ)).mul
    (((inverse h hi).clm_comp (contraction h hi)).linear (traceL (E := Plane)))
  simp only [ContinuousLinearMap.comp_zero,map_zero,mul_zero] at hh
  exact hh

end Curvature.Initial.GraphExtension.Decay
