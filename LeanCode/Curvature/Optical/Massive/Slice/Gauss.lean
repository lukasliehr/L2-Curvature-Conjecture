import Curvature.Optical.Massive.Slice.Scalar
import Curvature.Optical.Massive.Leaf
import Curvature.Optical.Massive.Hessian.Frame

/-!
# Unweighting the Gauss curvature

For `st:a16-massive:slice`, the negative-order input controls J times
the curvature. Apply the smooth multiplier for the reciprocal density
and then the rough product bound to an order-one scalar component.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sharp (X Cutoff)
open Sobolev (Hs Gradient HasWeakGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open Initial.PlanarMultipliers
open Initial.ForcedStrip.Norms (Horizontal Represents testProduct testProduct_apply)
open Initial.ForcedStrip.Measurable (testMap)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Planar.Multiplier (coeff smooth both)
open Sharp.Fractional (cost cost_pos)

variable {C₀ h η : ℝ} (P : Small C₀ h η)

theorem half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num

def gaussCost (C₀ : ℝ) := cost (1/2) * (2 + 8*C₀) * C₀

theorem gaussCost_nonneg (hC : 0 ≤ C₀) : 0 ≤ gaussCost C₀ := by
  have hc := cost_pos half
  unfold gaussCost
  positivity

theorem unweight (χ : Cutoff) :
    ∃ w : Horizontal (-(1/2)), Represents (coeff P.gauss) w ∧ ‖w‖ ≤ gaussCost C₀ * η := by
  have hC := P.positive
  have hη := P.bounds.size.1
  have hg := (Hessian.gauss_smooth P.toPlane).continuous
  have hw : CutTrace.Weak (-(1/2)) P.weightedGauss (C₀*η) :=
    CutTrace.Weak.of_size (by positivity) (P.J_smooth.continuous.mul hg)
      ((le_add_self).trans P.bounds.derivative)
  obtain ⟨v,hv,hn⟩ := hw.represents
  let f : X → ℝ := fun x => (P.J x)⁻¹
  have hf : ContDiff ℝ ∞ f := P.J_smooth.inv fun x => (P.J_pos x).ne'
  have hb (x : X) : |f x| ≤ 2 :=
    (abs_of_pos (inv_pos.mpr (P.J_pos x))).trans_le (P.inverseJ_bound x)
  have hd : eLpNorm (fderiv ℝ f) 2 volume ≤ ENNReal.ofReal (8*C₀) := by
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun x =>
      (Initial.EntireGraph.norm_gradient f x).symm))) (P.inverseJ_L2.trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hC.le P.bounds.size.2) (by norm_num))
  obtain ⟨A⟩ := both χ half hf hb (by positivity) hd (Or.inr rfl)
  have he : coeff f * (fun x => (P.weightedGauss x : ℂ)) = coeff P.gauss := by
    ext1 x
    simp only [Pi.mul_apply,coeff,f,Plane.weightedGauss,← Complex.ofReal_mul,
      inv_mul_cancel_left₀ (P.J_pos x).ne']
  refine ⟨A.op v,he ▸ A.smooth (smooth hf) hv,?_⟩
  refine (A.estimate v).trans ((mul_le_mul_of_nonneg_left hn
    ((norm_nonneg A.op).trans A.bound)).trans_eq ?_)
  simp only [gaussCost,mul_assoc]

def scalarCost (C₀ : ℝ) := cost (1/2) * gaussCost C₀

theorem scalarCost_nonneg (hC : 0 ≤ C₀) : 0 ≤ scalarCost C₀ :=
  mul_nonneg (cost_pos half).le (gaussCost_nonneg hC)

theorem scalar (χ : Cutoff) (v : Horizontal 1) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂volume, ‖Hs.physical zero_le_one v x‖ ≤ M) :
    ∃ u : Horizontal (-(1/2)), Represents (⇑(Hs.physical zero_le_one v) * coeff P.gauss) u ∧
      ‖u‖ ≤ scalarCost C₀ * η * (M + ‖v‖) := by
  obtain ⟨w,hw,hn⟩ := unweight P χ
  obtain ⟨g,hg⟩ := Hs.exists_gradient v
  have he := Hs.norm_one_sq hg
  have hg' : ‖g‖ ≤ ‖v‖ := le_of_sq_le_sq (by
    linarith [sq_nonneg ‖Hs.physical zero_le_one v‖]) (norm_nonneg v)
  let m := Hs.physical zero_le_one v
  have hm : eLpNorm m ⊤ volume ≤ ENNReal.ofReal M := eLpNormEssSup_le_of_ae_bound hb
  have hm' : MemLp (⇑m) ⊤ volume := ⟨(Lp.memLp m).1,hm.trans_lt ENNReal.ofReal_lt_top⟩
  have ha := represents (u := v) zero_le_one (f := ⇑m) .rfl
  obtain ⟨u,hu,hu'⟩ := rough_product χ half hm' (Lp.memLp g) hg
    (ha.lower half.2.le) (smooth (Hessian.gauss_smooth P.toPlane)).continuous hw
  refine ⟨u,hu,hu'.trans ?_⟩
  have hm₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal hM] at hm₁
  rw [Lp.norm_def] at hg'
  have hc := cost_pos half
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hm₁ hg') hc.le)
    hn (norm_nonneg w) (by positivity)).trans_eq ?_
  unfold scalarCost
  ring

end Curvature.Optical.Massive.Slice
