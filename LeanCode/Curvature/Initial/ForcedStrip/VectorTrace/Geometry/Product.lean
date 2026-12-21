import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Tensor

/-!
# Differentiating the tangent identity along a graph

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Differentiate
the identity only after composition with the graph. The derivative
of the raised column is found by differentiating its metric pairing.
Metric compatibility supplies the two connection corrections.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field form)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def raisedColumn (F : Phase) (g : Field) (w : Sphere) (T : Ambient → AmbientTensor 0 2)
    (s : ℝ) (j : Fin 2) (y : Plane) :=
  sharp (g (F.X w (s,y))) (T (F.X w (s,y))) (column F w s j y)

def endoColumn (F : Phase) (w : Sphere) (B : Ambient → AmbientTensor 1 1)
    (s : ℝ) (j : Fin 2) (y : Plane) :=
  endo (B (F.X w (s,y))) (column F w s j y)

variable {P : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere} {c : Ambient}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    (H : Datum P CL ε g k F) (hT : Regular (F.S w) T) (hB : Regular (F.S w) B)
    {s : ℝ} (hs : s ∈ Continuity.times 2)

local notation "X" => (fun y => F.X w (s,y))
local notation "C" => column F w s
local notation "Γ" => Chart.christoffel (field g)

include H hT hs

theorem smooth_raisedColumn (j : Fin 2) : ContDiff ℝ ∞ (raisedColumn F g w T s j) :=
  (smooth_slice ((H.ambient.joint_inverse F).restrict w).smooth hs).clm_apply
    ((covTwoL.contDiff.comp (smooth_slice hT.smooth hs)).clm_apply (smooth_column F w hs j))

theorem raisedColumn_product (i j : Fin 2) (y : Plane) (z : Ambient) :
    form (g (X y)) (fderiv ℝ (raisedColumn F g w T s j) y (axis i)) z +
      fderiv ℝ (field g) (X y) (C i y) (raisedColumn F g w T s j y) z =
    covTwo (T (X y)) (fderiv ℝ (C j) y (axis i)) z +
      covTwo (fderivWithin ℝ T (F.S w) (X y) (C i y)) (C j y) z := by
  have he : (fun a => (field g ∘ X) a (raisedColumn F g w T s j a)) =
      (fun a => (covTwoL ∘ (fun p => T (X p))) a (C j a)) := by
    funext a
    ext1 v
    exact sharp_pair (H.ambient.data.positive _) _ _ _
  have hg := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth
    ).differentiable (by simp) (X y)
  have hc := hg.hasFDerivAt.comp y ((F.chart w hs).1.differentiable (by simp) y).hasFDerivAt
  have ht := covTwoL.hasFDerivAt.comp y ((smooth_slice hT.smooth hs).differentiable
    (by simp) y).hasFDerivAt
  have hh := (hc.clm_apply ((smooth_raisedColumn H hT hs j).differentiable
    (by simp) y).hasFDerivAt).fderiv
  rw [he,(ht.clm_apply ((smooth_column F w hs j).differentiable
    (by simp) y).hasFDerivAt).fderiv] at hh
  have hd := DFunLike.congr_fun (DFunLike.congr_fun hh (axis i)) z
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,derivative_slice hT.smooth hs] at hd
  exact hd.symm

theorem raisedColumn_deriv (i j : Fin 2) (y : Plane) :
    fderiv ℝ (raisedColumn F g w T s j) y (axis i) +
      Γ (X y) (C i y) (raisedColumn F g w T s j y) =
    J F g w T (X y) (C i y) (C j y) + sharp (g (X y)) (T (X y)) (L F g w s i j y) := by
  have hp := H.ambient.data.positive (X y)
  apply (RicciCoordinates.form_invertible hp.det_pos.ne').injective
  ext1 z
  have he := raisedColumn_product H hT hs i j y z
  rw [(Local.of_radius H.ambient.data).patch.chart.compatible (mem_univ _),
    show field g (X y) = form (g (X y)) from rfl,raisedColumn,sharp_pair hp] at he
  rw [map_add,map_add,add_apply,add_apply,J,sharp_pair hp,sharp_pair hp,covTwo_tensorD,
    L,map_add,add_apply,raisedColumn]
  linear_combination he

omit H hT in
include hB in
theorem smooth_endoColumn (j : Fin 2) : ContDiff ℝ ∞ (endoColumn F w B s j) :=
  (endoL.contDiff.comp (smooth_slice hB.smooth hs)).clm_apply (smooth_column F w hs j)

omit H hT in
include hB in
theorem endoColumn_deriv (i j : Fin 2) (y : Plane) :
    fderiv ℝ (endoColumn F w B s j) y (axis i) + Γ (X y) (C i y) (endoColumn F w B s j y) =
      endo (F.tensorD g w B (X y) (C i y)) (C j y) + endo (B (X y)) (L F g w s i j y) := by
  have hb := endoL.hasFDerivAt.comp y ((smooth_slice hB.smooth hs).differentiable
    (by simp) y).hasFDerivAt
  have hd := DFunLike.congr_fun (hb.clm_apply ((smooth_column F w hs j).differentiable
    (by simp) y).hasFDerivAt).fderiv (axis i)
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,derivative_slice hB.smooth hs,endoL_apply] at hd
  rw [endo_tensorD,L,map_add]
  unfold endoColumn
  rw [hd]
  unfold column
  abel

omit hT hs in
theorem secondArray_tensor (h : Fields F g w V T B c ε) (hs : s ∈ Continuity.times 2)
    (i j : Fin 2) (y : Plane) :
    secondArray F g w V s i j y =
      J F g w T (X y) (C i y) (C j y) + endo (F.tensorD g w B (X y) (C i y)) (C j y) +
      sharp (g (X y)) (T (X y)) (L F g w s i j y) + endo (B (X y)) (L F g w s i j y) := by
  have he : U F g w V s j = raisedColumn F g w T s j + endoColumn F w B s j :=
    funext fun a => h.tangent _ (F.mem w ⟨hs,trivial⟩) _ (column_tangent H.inverse hs j a)
  have ht := (smooth_raisedColumn H h.tensor hs j).differentiable (by simp) y
  have hb := (smooth_endoColumn h.operator hs j).differentiable (by simp) y
  rw [secondArray,he,fderiv_add ht hb,add_apply,Pi.add_apply,map_add]
  have h₁ := raisedColumn_deriv H h.tensor hs i j y
  have h₂ := endoColumn_deriv (g := g) h.operator hs i j y
  calc
    _ = (fderiv ℝ (raisedColumn F g w T s j) y (axis i) +
          Γ (X y) (C i y) (raisedColumn F g w T s j y)) +
        (fderiv ℝ (endoColumn F w B s j) y (axis i) +
          Γ (X y) (C i y) (endoColumn F w B s j y)) := by abel
    _ = _ := by rw [h₁,h₂]; abel

end Curvature.Initial.ForcedStrip.VectorTrace
