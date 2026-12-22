import Curvature.Initial.RowForms.Trace
import Curvature.Initial.RowFields.Basic

/-!
# Scalar coordinate estimates in the first Sobolev norm

Use the actual compact coordinate fields. Scaling by the inverse
cap separation and taking a difference both preserve compact
support and transform the Cartesian gradient by the same rule.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowForms
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Sobolev (classicalGradient Gradient axis)
open DiagonalCaps (H1real)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


structure Bound (f : Space → ℝ) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  nonneg : 0 ≤ A
  value : eLpNorm f 2 volume ≤ ENNReal.ofReal A
  gradient : eLpNorm (classicalGradient f) 2 volume ≤ ENNReal.ofReal A

def fourCost := 2 * PacketSobolev.interpolation.toReal

theorem fourCost_nonneg : 0 ≤ fourCost := by unfold fourCost; positivity

theorem partial_sub {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    classicalGradient (f - g) = classicalGradient f - classicalGradient g := by
  funext x
  apply PiLp.ext
  intro i
  simp only [classicalGradient,fderiv_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x),WithLp.ofLp_toLp,Pi.sub_apply,PiLp.sub_apply,sub_apply]

theorem partial_smul {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    classicalGradient (c • f) = c • classicalGradient f := by
  funext x
  apply PiLp.ext
  intro i
  exact DFunLike.congr_fun (((hf.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv)
    (axis i)

namespace Bound
variable {f g : Space → ℝ} {A B : ℝ} (h : Bound f A)
include h

theorem enlarge (ha : A ≤ B) : Bound f B :=
  ⟨h.smooth,h.compact,h.nonneg.trans ha,h.value.trans (ENNReal.ofReal_le_ofReal ha),
    h.gradient.trans (ENNReal.ofReal_le_ofReal ha)⟩

theorem h1 : H1real f ≤ ENNReal.ofReal (2*A) := by
  rw [two_mul,ENNReal.ofReal_add h.nonneg h.nonneg]
  exact SelectedCartesian.h1 (h.smooth.of_le (by simp)) h.value h.gradient

theorem smul (c : ℝ) : Bound (c • f) (|c| * A) := by
  refine ⟨contDiff_const.smul h.smooth,h.compact.smul_left,mul_nonneg (abs_nonneg _) h.nonneg,?_,?_⟩
  · rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right h.value _
  rw [partial_smul h.smooth,eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right h.gradient _


theorem fourth : eLpNorm f 4 volume ≤ ENNReal.ofReal (fourCost * A) := by
  refine (four h.smooth h.compact).trans ((mul_le_mul_right h.h1 _).trans_eq ?_)
  rw [fourCost,mul_comm 2 PacketSobolev.interpolation.toReal,mul_assoc,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal PacketSobolev.interpolation_lt.ne]

theorem own_trace (P : Pair) (w : Sphere) :
    P.G.traceSup w f ≤ ENNReal.ofReal (2 * P.Ctr * A) := by
  have hh : eLpNorm f 2 volume ≤ ENNReal.ofReal (2*A) :=
    h.value.trans (ENNReal.ofReal_le_ofReal (by linarith only [h.nonneg]))
  have hk : ∀ a : ℝ≥0∞, a ^ (1/2:ℝ) * a ^ (1/2:ℝ) = a := by
    intro a
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1:ℝ)/2 + 1/2 = 1 by norm_num,ENNReal.rpow_one]
  refine (trace P w (h.smooth.of_le (by simp)) h.compact).trans
    ((mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow hh (by norm_num)) _)
      (ENNReal.rpow_le_rpow h.h1 (by norm_num))).trans_eq ?_)
  rw [mul_assoc,hk,← ENNReal.ofReal_mul P.g6.positive.le]
  congr 1
  ring

omit h in
theorem complex_lp (p : ℝ≥0∞) (μ : Measure Space) :
    eLpNorm (fun x => (f x : ℂ)) p μ = eLpNorm f p μ :=
  eLpNorm_congr_norm_ae (.of_forall fun _ => Complex.norm_real _)

theorem complex_trace (P : Pair) (w : Sphere) :
    P.G.traceSup w (fun x => (f x : ℂ)) ≤ ENNReal.ofReal (2 * P.Ctr * A) := by
  refine le_trans (le_of_eq ?_) (h.own_trace P w)
  exact iSup_congr fun _ => eLpNorm_congr_norm_ae (.of_forall fun _ => Complex.norm_real _)

theorem first (P : Pair) (w : Sphere) :
    RowFields.FirstBound P w (fun x => (f x : ℂ)) ((fourCost + 2 * P.Ctr) * A) := by
  have ht := P.g6.positive
  refine ⟨?_,(h.complex_trace P w).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left fourCost_nonneg) h.nonneg))⟩
  rw [complex_lp]
  exact h.fourth.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h.nonneg))

end Bound
end Curvature.Initial.RowForms
