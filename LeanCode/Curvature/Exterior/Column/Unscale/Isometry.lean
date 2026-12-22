import Curvature.Exterior.Column.Unscale.Affine

/-!
# Isometry and normal after returning to the original coordinates

For `st:fd094-1:comparison`, the two scale factors cancel in
the within-differential. Reflection remains on the output and
takes the reversed reference vector back to the future time axis.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column.Unscale

open Einstein (X SpatialVector Sym point metric)
open Einstein.BottomConstraints (domain Data domain_unique mem_domain)
open Reflected (C D model)
open Sobolev (axis)

variable {f : Fields} {ρ : ℝ} {p x : SpatialVector} {G : X → Sym 4}
    {F : X → X} {z : X} (d : Data f.S univ f.n f.g) (hρ : 0 < ρ)
    (h : UnitMap (f.scaled (16*ρ) p) (model ρ p G) F)

include d hρ h

theorem differential (hz : z ∈ domain f.S (ball p ρ)) (v : X) :
    fderivWithin ℝ (chart ρ p F) (domain f.S (ball p ρ)) z v =
      D (fderivWithin ℝ F (domain (f.scaled (16*ρ) p).S (ball 0 1)) (back ρ p z) v) := by
  have hm := maps hρ f p
  have hf := ((Registration.Scalar.smooth_of_germs h.extendsAt).differentiableOn
    (by simp) _ (hm hz)).hasFDerivWithinAt
  have hd := hf.comp z (derivative ρ p z).hasFDerivWithinAt hm
  have he := ((Reflected.C_deriv ρ p _).comp_hasFDerivWithinAt z hd).fderivWithin
    (domain_unique d.duration isOpen_ball _ hz)
  rw [chart,he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,smul_apply,
    smul_apply,ContinuousLinearMap.id_apply,map_smul,map_smul,smul_inv_smul₀ hρ.ne']

theorem isometry : Column.Isometry f (ball p ρ) (metric G) (chart ρ p F) := by
  refine ⟨fun _ hz => extension hρ h hz,?_⟩
  intro z hz v w
  rw [differential d hρ h hz,differential d hρ h hz,← metric_value hρ f p z,
    h.metric _ (maps hρ f p hz)]
  rfl

theorem velocity (hz : z ∈ domain f.S (ball p ρ)) :
    push f (ball p ρ) (chart ρ p F) z =
      D (push (f.scaled (16*ρ) p) (ball 0 1) F (back ρ p z)) := by
  rw [push,push,differential d hρ h hz,normal_value hρ]

theorem initial (hx : x ∈ ball p ρ) : push f (ball p ρ) (chart ρ p F) (point 0 x) = axis 0 := by
  have hz : point 0 x ∈ domain f.S (ball p ρ) :=
    mem_domain.mpr ⟨left_mem_Icc.mpr d.duration.le,hx⟩
  rw [velocity d hρ h hz,event,Einstein.point_time,zero_div,Einstein.spacePart_point,
    neg_eq_iff_eq_neg.mp (h.initial _ (spatial hρ hx)),map_neg,Reflected.D_zero,neg_neg]

theorem close (hz : z ∈ domain f.S (ball p ρ)) :
    ‖push f (ball p ρ) (chart ρ p F) z - axis 0‖ ≤ 1/100 := by
  rw [velocity d hρ h hz,← Reflected.D_norm, map_sub,Reflected.D_D,Reflected.D_zero]
  have hc := h.close _ (maps hρ f p hz)
  rwa [← norm_neg,neg_sub,sub_neg_eq_add,add_comm,← sub_neg_eq_add] at hc

end Curvature.Exterior.Column.Unscale
