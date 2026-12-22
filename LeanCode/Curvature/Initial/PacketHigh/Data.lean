import Curvature.Initial.PacketHigh.Divergence
import Curvature.Initial.PacketHigh.Lower
import Curvature.Initial.FarSkew.Phase

/-!
# The hypotheses of the high-shell integration lemma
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

def cost (K B : ℝ) := max 1 (max B (max (3*density*K) (3*π/2*K)))

theorem cost_one (K B : ℝ) : 1 ≤ cost K B := le_max_left ..

theorem transverse (D : Input P ε) (w : Sphere) (x : Space) :
    1/2 ≤ fderiv ℝ (fun y => Inversion.p D.u plus (y,w)) x w.val := by
  have he := (abs_real_inner_le_norm (CapTests.q D.geometry w x - w.val) w.val).trans
    (mul_le_mul_of_nonneg_right (FarSkew.error_bound D w x) (norm_nonneg _))
  rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one] at he
  rw [Inversion.p,Optical.NormalData.signed_plus]
  change 1/2 ≤ fderiv ℝ (D.geometry.phase w).u x w.val
  rw [CapTests.differential]
  linarith only [(abs_le.mp he).1,D.bound]

theorem exterior (_h : Sizes D W K) : ShellIntegration.Exterior (amplitude D W) := by
  refine ⟨3/2,fun x hx w i => ?_⟩
  have he : (fun y => amplitude D W (y,w)) =ᶠ[𝓝 x] fun _ => (W.background w : ℂ) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun _ hy => congrArg Complex.ofReal (W.exterior D plus hy.le w)
  rw [Differentiate.partialX,he.fderiv_eq (𝕜 := ℝ),fderiv_const_apply]
  rfl

theorem band_cast (h : Band D W B) {b : Inversion.Amplitude}
    (he : amplitude D W = b) (hb : Bounded b) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (f : Bounds.D) (hf : Shell Λ f) :
    extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (B*W.V ε) * ‖f.val‖ₑ := by
  subst b
  exact h.band hb hΛ (hf.band hΛ)

theorem data (h : Sizes D W K) (hf : ∀ i, Sizes D (flux W i) K)
    (h₁ : Band D one B) (h₂ : Band D W B) (h₃ : ∀ i, Band D (flux W i) B)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ShellIntegration.Data D.phase plus (amplitude D W) (cost K B) (W.V ε) Λ := by
  have hv := (W.size D.small).1
  have hp := D.size.1.trans_le hv
  have ha : B ≤ cost K B := (le_max_left ..).trans (le_max_right ..)
  have hc : 3*density*K ≤ cost K B :=
    (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hd : 3*π/2*K ≤ cost K B :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨D.comparison.affine,WordDerivatives.smooth h,WordDerivatives.bounded h,exterior h,
    cost_one ..,hp,hΛ,transverse D,fun ν => ?_,fun w ν => ?_,fun f hs => ?_,
    fun f hs => ?_,fun i f hs => ?_⟩
  · exact (fourth_sum hf ν).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hc hv D.size.1.le (zero_le_one.trans (cost_one ..))))
  · exact (difference_sum hf w ν).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul hd hv D.size.1.le
        (zero_le_one.trans (cost_one ..))) dist_nonneg))
  · have hh := band_cast h₁ (ScalarPacket.one_eq D) Symbol.one.bounded hΛ f hs
    rw [ScalarPacket.one_size,mul_one] at hh
    exact hh.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _)
  · exact (h₂.band _ hΛ (hs.band hΛ)).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hp.le)) _)
  · exact (band_cast (h₃ i) (ScalarPacket.flux_eq D W i) _ hΛ f hs).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hp.le)) _)

end Curvature.Initial.PacketHigh
