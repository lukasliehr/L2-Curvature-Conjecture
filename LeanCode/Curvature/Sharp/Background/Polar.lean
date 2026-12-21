import Curvature.Sharp.Setting.Basic
import Curvature.Measure.BallVolume
import Curvature.Extension.Ball.Density.Polar

/-!
# Plane volume and polar integration

Items (B7) and (B12) of Remark 23.3. The extended and Bochner
versions use Borel volume. In particular the value chosen at the
origin does not affect the integral.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)
open Metric

theorem area (x : X) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal π ∧
    volume (closedBall x r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal π :=
  ⟨EuclideanSpace.volume_ball_fin_two _ _,EuclideanSpace.volume_closedBall_fin_two _ _⟩

theorem area_real (x : X) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = π*r^2 ∧ volume.real (closedBall x r) = π*r^2 := by
  simp only [measureReal_def,(area x r).1,(area x r).2,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm,and_self]

theorem circle_mass : (volume : Measure X).toSphere univ = ENNReal.ofReal (2*π) := by
  rw [Measure.toSphere_apply_univ,show Module.finrank ℝ X = 2 from finrank_euclideanSpace_fin,
    (area _ _).1,ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem polar_map :
    MeasurePreserving (fun p : Ioi (0 : ℝ) × sphere (0 : X) 1 => p.1.val • p.2.val)
      ((Measure.volumeIoiPow 1).prod (volume : Measure X).toSphere) volume := by
  simpa only [X,Domain,finrank_euclideanSpace_fin,show (2:ℕ)-1=1 from rfl] using
    measurePreserving_polar X

theorem polar {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : X, f ‖x‖) = ENNReal.ofReal (2*π) * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * f r := by
  rw [Extension.Ball.Density.polar_center (f := fun x : X => f ‖x‖) 0 (hf.comp measurable_norm),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hn (w : sphere (0:X) 1) : ‖(0:X) + r • w.val‖ = r := by
    rw [zero_add,norm_smul,norm_eq_of_mem_sphere w,Real.norm_of_nonneg (mem_Ioi.mp hr).le,mul_one]
  simp only [hn,lintegral_const,circle_mass,show (2:ℕ)-1=1 from rfl,pow_one]
  ac_rfl

theorem radial_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} :
    Integrable (fun x : X => f ‖x‖) volume ↔
      IntegrableOn (fun r : ℝ => r • f r) (Ioi 0) := by
  simpa only [X,Domain,finrank_euclideanSpace_fin,show (2:ℕ)-1=1 from rfl,pow_one] using
    (integrable_fun_norm_addHaar (volume : Measure X) (f := f))

theorem radial_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x : X, f ‖x‖) = (2*π) • ∫ r in Ioi (0:ℝ), r • f r := by
  rw [integral_fun_norm_addHaar volume f,show Module.finrank ℝ X = 2 from finrank_euclideanSpace_fin,
    show volume.real (ball (0:X) 1) = π from unitBallVolume_two,show (2:ℕ)-1=1 from rfl]
  simp only [pow_one,mul_smul,two_smul]

end Curvature.Sharp
