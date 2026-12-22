import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Basic

/-!
# Covariant differentiation of a rank-one endomorphism

Lemma 49.26 (`st:initial-angular:Z-bounds`). For any two regular
vector fields lower the first slot by the actual ambient metric.
The derivative of the metric cancels the connection on the input
slot, leaving the two differentiated vectors.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (frame length)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open FirstNormal (outer outer_apply outer_length closed_eq)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

open FirstNormal (endo_injective tensor_triangle)
local notation "S" => F.S w
variable {U V : Ambient → Ambient}

def rankOne (g : Field) (U V : Ambient → Ambient) (x : Ambient) :=
  outer (g x) (U x) (V x)

theorem endo_add (U V : AmbientTensor 1 1) (Y : Ambient) :
    endo (U + V) Y = endo U Y + endo V Y := by
  rw [← endoL_apply,map_add,add_apply,endoL_apply,endoL_apply]

theorem tensorD_add {A B : Ambient → AmbientTensor 1 1}
    (hA : Regular S A) (hB : Regular S B) (hx : x ∈ S) (g : Field) (Y : Ambient) :
    F.tensorD g w (A+B) x Y = F.tensorD g w A x Y + F.tensorD g w B x Y := by
  apply endo_injective
  ext1 Z
  rw [endo_add,endo_tensorD,endo_tensorD,endo_tensorD,fderivWithin_add (F.unique w x hx)
    (hA.smooth.differentiableOn (by simp) _ hx) (hB.smooth.differentiableOn (by simp) _ hx),
    add_apply,Pi.add_apply,endo_add,endo_add,endo_add,map_add]
  abel

include H

theorem pair_derivative (hu : Regular S U) (hx : x ∈ S) (Y Z : Ambient) :
    fderivWithin ℝ (fun z => form (g z) (U z) Z) S x Y =
      form (g x) (F.vectorD g w U x Y) Z +
        form (g x) (U x) (Chart.christoffel (field g) x Y Z) := by
  have hg := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth
    ).differentiable (by simp) x
  have hd := (hu.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hh := hg.hasFDerivAt.hasFDerivWithinAt.clm_apply hd
  have he := DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ Z).hasFDerivAt.comp_hasFDerivWithinAt
    x hh).fderivWithin (F.unique w x hx)) Y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.apply_apply,add_apply] at he
  rw [(Local.of_radius H.ambient.data).patch.chart.compatible (mem_univ _)] at he
  change fderivWithin ℝ (fun z => field g z (U z) Z) S x Y = _
  rw [Phase.vectorD,map_add,add_apply,add_assoc]
  exact he

theorem rankOne_derivative (hu : Regular S U) (hv : Regular S V)
    (hx : x ∈ S) (Y : Ambient) :
    F.tensorD g w (rankOne g U V) x Y =
      outer (g x) (F.vectorD g w U x Y) (V x) +
        outer (g x) (U x) (F.vectorD g w V x Y) := by
  apply endo_injective
  ext1 Z
  let eval := (ContinuousLinearMap.apply ℝ Ambient Z).comp endoL
  let b := fun z => form (g z) (U z) Z
  have hc : Regular S (rankOne g U V) := regular_outer H hu hv
  have hr := hc.smooth.differentiableOn (by simp) x hx
  have he := (eval.hasFDerivAt.comp_hasFDerivWithinAt x hr.hasFDerivWithinAt).fderivWithin
    (F.unique w x hx)
  have ht : eval ∘ rankOne g U V = fun z => b z • V z :=
    funext fun z => outer_apply (g z) (U z) (V z) Z
  have hb : Regular S b := (((H.ambient.joint_form F).restrict w).apply hu).apply
    ((JointRegular.constant (F := F) Z).restrict w)
  rw [ht,fderivWithin_fun_smul (F.unique w x hx)
    (hb.smooth.differentiableOn (by simp) _ hx)
    (hv.smooth.differentiableOn (by simp) _ hx)] at he
  have hd := DFunLike.congr_fun he.symm Y
  rw [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply] at hd
  change endo (fderivWithin ℝ (rankOne g U V) S x Y) Z = _ at hd
  unfold b at hd
  rw [pair_derivative H hu hx] at hd
  rw [endo_tensorD,endo_add,hd,rankOne,outer_apply,outer_apply,outer_apply,outer_apply,
    show F.vectorD g w V x Y = fderivWithin ℝ V S x Y + Chart.christoffel (field g) x Y (V x) from rfl,
    map_smul,add_smul,smul_add]
  abel

theorem rankOne_derivative_le (hu : Regular S U) (hv : Regular S V)
    (hx : x ∈ S) (Y : Ambient) :
    Norms.length (g x) (F.tensorD g w (rankOne g U V) x Y) ≤
      vectorSize g V x * length (g x) (F.vectorD g w U x Y) +
      length (g x) (F.vectorD g w V x Y) * vectorSize g U x := by
  rw [rankOne_derivative H hu hv hx]
  exact (tensor_triangle ..).trans_eq (by
    rw [outer_length (H.ambient.data.positive x),outer_length (H.ambient.data.positive x)]
    rfl)

end Curvature.Initial.ForcedStrip.SecondNormal
