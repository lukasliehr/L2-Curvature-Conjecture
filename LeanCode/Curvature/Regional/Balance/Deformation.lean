import Curvature.Regional.Balance.Tensor
import Curvature.Regional.Estimate
import Curvature.Registration.Family.Fields.Bounds

/-!
# Deformation in the actual reference frame

The original acceleration and second form enter the pointwise
divergence identity even at a retained upper face. The spatial
current estimate uses the original observer and the same orientation
as the curvature components in the trilinear estimate.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool}

def acceleration (R : UnitSlab terminal) (p : R.M) := current R p (R.C.acceleration p)

theorem acceleration_bound (R : UnitSlab terminal) (p : R.M) :
    |acceleration R p| ≤ R.logLength p * (1/8 * length R (R.C.metric.jetTensor 0) p ^ 2) := by
  letI := tangent_finite L p
  let b := R.C.frame p
  have hw : Bel.IsWeyl (R.C.metric.flat p) (R.C.metric.jetTensor 0 p) := curvature_weyl R p
  have hb : Observer.LorentzFrame (R.C.metric.flat p).toLinearMap b 0 := R.C.orthonormal p
  have he := (frame R p).energy_density R.C.metric hw |>.2
  rw [Bel.entries_leftDual hb rfl,(hw.entries hb).dual_blocks.1] at he
  have ho : R.g p (R.T p) (R.C.acceleration p) = 0 :=
    (R.C.metric.symm _ _ _).trans (R.C.acceleration_orthogonal p)
  have hc := (frame R p).spatial_bound R.C.metric hw ho
  have hp := Bel.Q_pairs hw hb b.orientation
  rw [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply,R.C.metric.symm p (R.C.acceleration p) (R.T p),ho,
    mul_zero,add_zero,he] at hc
  rw [acceleration,current_apply,hp.exchange,hp.second,R.logLength_acceleration]
  exact hc

variable {c : Choices} {s : Setup c} {d : ReferenceData s} {C η : ℝ}
    (Z : ReferenceSlab d terminal C η) {B : Region} (A : Chart Z.R B)

theorem lapse_bounds (hsmall : C * η ≤ 1/2) (p : Z.R.M) : Z.R.n p ∈ Icc (1/2) (3/2) := by
  have hm : 0 ≤ C * η := mul_nonneg (zero_le_one.trans Z.bounds.constant) Z.bounds.size.1.le
  have he : ‖Z.R.n p - 1‖ₑ ≤ ENNReal.ofReal (C * η) :=
    (le_iSup (fun q => ‖Z.R.n q - 1‖ₑ) p).trans (le_self_add.trans Z.bounds.lapse)
  rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_le_ofReal_iff hm] at he
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem acceleration_small (hsmall : C * η ≤ 1/2) (p : Z.R.M) :
    |acceleration Z.R p| ≤ 2 * C * η * (1/8 * length Z.R (Z.R.C.metric.jetTensor 0) p ^ 2) := by
  have hn : 0 ≤ C * η := mul_nonneg (zero_le_one.trans Z.bounds.constant) Z.bounds.size.1.le
  have he : ENNReal.ofReal (Z.R.logLength p) ≤ 2 * ENNReal.ofReal (C * η) :=
    (Z.R.log_lapse_le (fun q => (lapse_bounds Z hsmall q).1) ⟨Z.R.τ p,Z.R.slab.values p⟩
      ⟨p,rfl⟩).trans (mul_le_mul_right (le_add_self.trans Z.bounds.lapse) _)
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  rw [← mul_assoc] at he
  exact (acceleration_bound Z.R p).trans (mul_le_mul_of_nonneg_right he (by positivity))

namespace Chart
variable {R : UnitSlab terminal} {B : Region} (A : Chart R B) {z : ChartPoint}

theorem log_lapse (hz : z ∈ B.O) (i : Spatial) :
    fderivWithin ℝ (Real.log ∘ B.n) B.O z (A.adapted hz i.succ) =
      R.C.a i (A.Y z) := by
  have hL : SmoothScalar L (Real.log ∘ R.n) :=
    R.C.lapse_smooth.log fun q => lapse_pos (R.C.timelike q)
  have he : EqOn ((Real.log ∘ R.n) ∘ A.Y) (Real.log ∘ B.n) B.O :=
    fun w hw => congrArg Real.log (A.lapse w hw)
  have hc := mfderiv_comp_mfderivWithin z (hL.mdifferentiable (A.Y z))
    ((A.smooth _ hz).mdifferentiableWithinAt (by simp)) (B.unique _ hz).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hz)] at hc
  refine (DFunLike.congr_fun hc (A.adapted hz i.succ)).trans ?_
  change mvfderiv L (Real.log ∘ R.n) (A.Y z) (A.dY z (A.adapted hz i.succ)) = _
  rw [A.adapted_push hz,R.C.acceleration_log]
  rfl

theorem acceleration_eq (hz : z ∈ B.O) :
    (∑ i : Spatial, Bel.entries (A.adapted hz) (B.bel z) i.succ 0 0 0 *
        fderivWithin ℝ (Real.log ∘ B.n) B.O z (A.adapted hz i.succ)) =
      acceleration R (A.Y z) := by
  rw [acceleration,R.C.acceleration_expansion,map_sum,A.bel_entries hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [A.log_lapse hz,map_smul,smul_eq_mul,current_entry,mul_comm]

theorem contraction_eq (hz : z ∈ B.O) :
    (∑ i : Spatial, ∑ j : Spatial, Bel.entries (A.adapted hz) (B.bel z) i.succ j.succ 0 0 *
        B.k z (A.adapted hz i.succ) (A.adapted hz j.succ)) =
      contraction R (R.C.metric.jetTensor 0) (A.Y z) := by
  rw [A.bel_entries hz,contraction]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [A.second hz,A.adapted_push hz,A.adapted_push hz]
  rfl

theorem deformation (hz : z ∈ B.O) :
    B.Divergence (B.current B.P) z =
      3 * acceleration R (A.Y z) + 3 * contraction R (R.C.metric.jetTensor 0) (A.Y z) := by
  rw [(Bel.Comparison.deformation B hz (A.adapted hz) (A.adapted_ortho hz)
    (A.adapted_zero hz)).1,A.acceleration_eq hz,A.contraction_eq hz]

end Chart
end Curvature.Regional.Balance
