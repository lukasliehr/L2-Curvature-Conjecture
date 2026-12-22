import Curvature.Initial.ScalarPacket.Basic
import Curvature.Initial.AngularIncrement
import Curvature.Initial.SelectedCartesian.First
import Curvature.Initial.SmoothProfile.Amplitude
import Curvature.Initial.PacketSobolev.Fourier

/-!
# Angular increments of the Cartesian profile gradient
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

open CapArea (frame)
open SmoothProfile (dr remainder spatial)
open AngularIncrement (angular)

def rem (D : Input P ε) (W : Word) (z : Space × Sphere) := remainder D W z.1 z.2

theorem rem_smooth (D : Input P ε) (W : Word) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (rem D W) :=
  (SmoothProfile.amplitude_smooth D W).sub
    ((SmoothProfile.background_smooth W).comp contMDiff_snd)

theorem read (D : Input P ε) (W : Word) (w : Sphere) (e : planeAt w) :
    angular (rem D W) w e = innerSL ℝ ((frame w).repr e) ∘ dr D W w := by
  funext x
  let L := RoundCaps.differential (remainder D W x) w
  have he := congrArg L ((frame w).sum_repr e)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [Function.comp_apply,innerSL_apply_apply,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  exact he.symm

theorem gradient_read (D : Input P ε) (W : Word) (w : Sphere) (e : planeAt w)
    (he : ‖e‖ = 1) (x : Space) :
    ‖classicalGradient (angular (rem D W) w e) x‖ ≤ ‖classicalGradient (dr D W w) x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq,read]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hd := ((SmoothProfile.dr_smooth D W w).differentiable (by simp) x).hasFDerivAt
  let L := innerSL ℝ ((frame w).repr e)
  change ‖fderiv ℝ (L ∘ dr D W w) x (axis i)‖ ≤ _
  rw [(L.hasFDerivAt.comp x hd).fderiv,ContinuousLinearMap.comp_apply]
  have hl : ‖L‖ = 1 := (innerSL_apply_norm ..).trans (((frame w).repr.norm_map e).trans he)
  exact (L.le_opNorm _).trans_eq (by rw [hl,one_mul]; rfl)

theorem increment (h : Sizes D W K) (w ν : Sphere) :
    eLpNorm (fun x => classicalGradient (spatial D W w) x -
      classicalGradient (spatial D W ν) x) 2 volume ≤
      ENNReal.ofReal (π/2 * (K*ε) * dist w ν) := by
  have he : 0 ≤ K*ε := mul_nonneg (zero_le_one.trans h.one) D.size.1.le
  have hb (z : Sphere) (e : planeAt z) (hu : ‖e‖ = 1) :
      eLpNorm (classicalGradient (angular (rem D W) z e)) 2 volume ≤ ENNReal.ofReal (K*ε) := by
    have hs := (SmoothProfile.dr_smooth D W z).of_le (by simp : (1:ℕ∞ω) ≤ (∞:ℕ∞ω))
    have hc := PacketSobolev.supported (SmoothProfile.dr_off D W z)
    refine (eLpNorm_mono (gradient_read D W z e hu)).trans ?_
    exact (SelectedCartesian.h1_lower hs (hs.continuous.memLp_of_hasCompactSupport hc)
      (Sobolev.classicalGradient_memLp hs hc 2)).2.trans (h.mixed z)
  have hh := AngularIncrement.gradient_increment (rem_smooth D W) he hb ν w
  have he' (v : Sphere) : classicalGradient (fun x => rem D W (x,v)) =
      classicalGradient (spatial D W v) := by
    funext x
    simp only [classicalGradient,rem,remainder,fderiv_sub_const]
    rfl
  rw [he',he'] at hh
  rw [Subtype.dist_eq,dist_eq_norm]
  exact hh

end Curvature.Initial.PacketHigh
