import Curvature.FIO.Cubes.Jacobian
import Curvature.FIO.Cubes.Taylor
import Curvature.FIO.Cubes.Gram

/-!
# The operator with a frequency affine phase

Lemma 26.5 (`fio:cubes`). The exponential prefactor has modulus one,
so the Jacobian comparison applies to this output without losing
any constant.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Branch.Data

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (N : Scale)

variable {z : X} (hz : z ≠ 0)

def modulation (z x : X) := e (d.Φ σ N x z - ⟪d.Y σ N z x,z⟫)

theorem frozen_eq (f : D) (z x : X) :
    Cubes.phase (d.affine σ N z) f x =
      d.modulation σ N z x * Cubes.phase Cubes.flat f (d.Y σ N z x) := by
  rw [Cubes.phase,Cubes.phase,mul_smul_comm,← integral_const_mul]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  refine .of_forall fun ξ => ?_
  simp only [affine,Cubes.flat,modulation,e,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

include hz

theorem affine_measurable : Measurable (Function.uncurry (d.affine σ N z)) := by
  have hc := (d.smooth_Y σ N hz).continuous
  exact ((((d.smooth_x σ N z).continuous.sub (hc.inner continuous_const)).comp
    continuous_fst).add ((hc.comp continuous_fst).inner continuous_snd)).measurable

theorem frozen_mem (f : D) : MemLp (Cubes.phase (d.affine σ N z) f) 2 := by
  have hc := (d.smooth_Y σ N hz).continuous
  refine Cubes.phase_mem d.compact (fun _ hx => d.affine_outside σ N hz hx) f ?_
  rw [funext (d.frozen_eq σ N f z)]
  have he : Continuous e := continuous_iff_continuousAt.mpr fun t =>
    (Initial.PhaseExponential.derivative t).continuousAt
  exact (he.comp ((d.smooth_x σ N z).continuous.sub (hc.inner continuous_const))).mul
    ((Cubes.flat_continuous f).comp hc)

def frozen (hz : z ≠ 0) (f : D) : Scalar := (d.frozen_mem σ N hz f).toLp _

theorem frozen_ae (f : D) :
    ⇑(d.frozen σ N hz f) =ᵐ[volume] Cubes.phase (d.affine σ N z) f :=
  (d.frozen_mem σ N hz f).coeFn_toLp

theorem frozen_norm (f : D)
    (hd : ∀ x, ‖fderiv ℝ (d.Y σ N z) x - ContinuousLinearMap.id ℝ X‖ ≤ 1/64) :
    (15/16:ℝ) * ‖f.val‖ ≤ ‖d.frozen σ N hz f‖ := by
  refine Cubes.frozen_lower (d.smooth_Y σ N hz) hd f _ ?_
  filter_upwards [d.frozen_ae σ N hz f] with x hx
  rw [hx,frozen_eq,norm_mul,modulation,Cubes.e_norm,one_mul]

end Curvature.FIO.Branch.Data
