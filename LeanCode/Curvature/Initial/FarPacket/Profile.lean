import Curvature.Initial.FarPacket.Basic
import Curvature.Initial.CapSupply
import Curvature.Initial.SmoothProfile

/-!
# Single cap estimates for one real profile

The background is retained as a separate angular function. The
operator norm of the angular derivative of the remainder is at
most the square sum in the fixed round frame.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε B c Λ : ℝ} (D : Input P ε) (W : Word)

open SmoothProfile (remainder dr)

def cost (P : Parameters) (W : Word) := (SmoothProfile.words P W).choose

theorem cost_one (P : Parameters) (W : Word) : 1 ≤ cost P W :=
  (SmoothProfile.words P W).choose_spec.1

theorem sizes : Sizes D W (cost P W) := (SmoothProfile.words P W).choose_spec.2 D

include D in
theorem pos : 0 < W.V ε := D.small.1.trans_le (W.size D.small).1

def bg (W : Word) (w : Sphere) := (W.background w : ℂ)
def rem (z : Space × Sphere) := (remainder D W z.1 z.2 : ℂ)

theorem symbol_eq : CapSupply.amplitude (bg W) (rem D W) = amplitude D W := by
  funext z
  simp [CapSupply.amplitude,bg,rem,remainder,amplitude]

theorem rem_smooth :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℂ) ∞ (rem D W) :=
  Complex.ofRealCLM.contDiff.contMDiff.comp (sizes D W).toBoundsBeforeNormalization.regular_remainder

theorem angular (x : Space) (w : Sphere) :
    ‖RoundCaps.differential (fun z => rem D W (x,z)) w‖ ≤ ‖dr D W w x‖ := by
  let L := RoundCaps.differential (fun z => rem D W (x,z)) w
  have he (v : planeAt w) : L v = ((AngularChain.d (remainder D W x) w v : ℝ) : ℂ) := by
    have hh := (sizes D W).toBoundsBeforeNormalization.regular_remainder
    have hc : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (remainder D W x) :=
      hh.comp (contMDiff_const.prodMk contMDiff_id)
    exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp w.val
      ((AngularChain.extension (hc w)).differentiableAt (by simp)).hasFDerivAt).fderiv v.val
  have hl : Current.mapLength (CapArea.frame w) L.toLinearMap = ‖dr D W w x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
    unfold Current.mapLength Current.length
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    change ‖L (CapArea.frame w i)‖^2 = _
    rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  exact L.opNorm_le_bound (norm_nonneg _) fun v =>
    (Current.norm_apply_le (CapArea.frame w) L.toLinearMap v).trans_eq (by rw [hl])

theorem symbol : CapSupply.Symbol (bg W) (rem D W) (cost P W * W.V ε) := by
  have h := sizes D W
  have hp := zero_le_one.trans h.one
  have he := mul_le_mul_of_nonneg_left (W.size D.small).1 hp
  refine ⟨mul_nonneg hp (pos D W).le,
    Complex.measurable_ofReal.comp (SmoothProfile.background_smooth W).continuous.measurable,
    (rem_smooth D W).continuous.measurable,fun x hx w => ?_,fun x => ?_,fun w => ?_,
    fun z => ?_,fun x w => ?_⟩
  · rw [rem,h.off x w hx.le,Complex.ofReal_zero]
  · exact ((rem_smooth D W).comp (contMDiff_const.prodMk contMDiff_id)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  · rw [bg,Complex.norm_real]
    exact (le_add_of_nonneg_right (show 0 ≤ SmoothProfile.backgroundSize W w from
      Real.sqrt_nonneg _)).trans (h.background w)
  · rw [rem,Complex.norm_real]
    exact (h.low z.1 z.2).trans he
  exact (angular D W x w).trans ((h.angular x w).trans he)

theorem side_cap {A : Caps} (s : Side A) :
    s.CapBound D.geometry normalization
      (CapSupply.scalarCost P A.C₀ A.c * (cost P W * W.V ε)) (amplitude D W) :=
  symbol_eq D W ▸ CapSupply.side_cap D s (symbol D W)

end Curvature.Initial.FarPacket
