import Curvature.Initial.PacketHigh.Angular
import Curvature.Initial.AuxiliaryMetric.Density

/-!
# Fourth norm and angular difference of the flux divergence
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PacketHigh
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open Bounds (Bounded)
open ScalarAssembly (Partitions band BallSupport extended P6 Symbol block pair)
open ScalarPacket (Band High flux leading one)
open SmoothProfile (Sizes)
open Optical.NormalData (plus)
open WordDerivatives (amplitude)
open ScalarSigns (timesRadius timesRadius_ae)
open Sobolev (classicalGradient axis)
open ShellIntegration (Shell)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {j k l : ℕ}

open SmoothProfile (spatial)
open Differentiate (partialX)
open ShellIntegration (divergence)

def density := (2:ℝ)^(3/8:ℝ)

theorem density_pos : 0 < density := by unfold density; positivity

theorem fourth (h : Sizes D W K) (j : Fin 3) (w : Sphere) :
    eLpNorm (fun x => partialX j (amplitude D W) (x,w)) 4 volume ≤
      ENNReal.ofReal (density * K * ε) := by
  have hh := (AuxiliaryMetric.compare D.graph.metric D.graph.comparable
    (classicalGradient (spatial D W w)) 4).1
  rw [← D.volume_eq,show (2:ℝ)* (4:ℝ≥0∞).toReal = 8 by norm_num] at hh
  rw [mul_assoc,ENNReal.ofReal_mul density_pos.le]
  exact (eLpNorm_mono (WordDerivatives.component h j w)).trans
    (hh.trans (mul_le_mul_right (h.four w) _))

theorem difference (h : Sizes D W K) (i : Fin 3) (w ν : Sphere) :
    eLpNorm (fun x => partialX i (amplitude D W) (x,w) -
      partialX i (amplitude D W) (x,ν)) 2 volume ≤
      ENNReal.ofReal (π/2 * (K*ε) * dist w ν) := by
  refine le_trans (eLpNorm_mono ?_) (increment h w ν)
  intro x
  have he (z : Sphere) : partialX i (amplitude D W) (x,z) =
      ((classicalGradient (spatial D W z) x i : ℝ) : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x
      ((Differentiate.slice h.smooth z).differentiable (by simp) x).hasFDerivAt).fderiv (axis i)
  rw [he,he,← Complex.ofReal_sub,Complex.norm_real]
  exact PiLp.norm_apply_le (classicalGradient (spatial D W w) x -
    classicalGradient (spatial D W ν) x) i

private theorem three {q : ℝ≥0∞} (hq : 1 ≤ q) {u : Fin 3 → Space → ℂ}
    (hu : ∀ i, Continuous (u i)) (hb : ∀ i, eLpNorm (u i) q volume ≤ ENNReal.ofReal A) :
    eLpNorm (fun x => ∑ i, u i x) q volume ≤ ENNReal.ofReal (3*A) := by
  rw [show (fun x => ∑ i, u i x) = ∑ i, u i from funext fun _ => (Finset.sum_apply ..).symm]
  refine (eLpNorm_sum_le (s := Finset.univ) (fun i _ => (hu i).aestronglyMeasurable) hq).trans
    ((Finset.sum_le_sum (fun i _ => hb i)).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  simp

variable (h : ∀ j, Sizes D (flux W j) K)
local notation "F" => ShellIntegration.divergence D.phase plus (amplitude D W)
include h

theorem fourth_sum (w : Sphere) :
    eLpNorm (fun x => F (x,w)) 4 volume ≤ ENNReal.ofReal (3*density*K*ε) := by
  simp only [ShellIntegration.divergence,Finset.sum_apply,← ScalarPacket.flux_eq]
  rw [show 3*density*K*ε = 3*(density*K*ε) by ring]
  exact three (u := fun i x => partialX i (amplitude D (flux W i)) (x,w))
    (by norm_num) (fun i => (Differentiate.partial_smooth
      (WordDerivatives.smooth (h i)) i).continuous.comp (continuous_id.prodMk continuous_const))
    (fun i => fourth (h i) i w)

theorem difference_sum (w ν : Sphere) :
    eLpNorm (fun x => F (x,w) - F (x,ν)) 2 volume ≤
      ENNReal.ofReal (3*π/2*K*ε*dist w ν) := by
  have hc (i : Fin 3) (w : Sphere) : Continuous (fun x =>
      partialX i (amplitude D (flux W i)) (x,w)) :=
    (Differentiate.partial_smooth (WordDerivatives.smooth (h i)) i).continuous.comp
      (continuous_id.prodMk continuous_const)
  simp only [ShellIntegration.divergence,Finset.sum_apply,← ScalarPacket.flux_eq,← Finset.sum_sub_distrib]
  rw [show 3*π/2*K*ε*dist w ν = 3*(π/2*(K*ε)*dist w ν) by ring]
  exact three (u := fun i x => partialX i (amplitude D (flux W i)) (x,w) -
    partialX i (amplitude D (flux W i)) (x,ν)) (by norm_num)
    (fun i => (hc i w).sub (hc i ν)) (fun i => difference (h i) i w ν)

end Curvature.Initial.PacketHigh
