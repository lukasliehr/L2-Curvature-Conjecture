import Curvature.Initial.BandIsometry.Basic
import Curvature.Initial.ScalarFreeze.Pair

/-!
# Low-frequency scalar comparison

For `st:scalar-assembly:band-isometry-prop`, use the ball estimate
(P8) both on low bands and on the entire ball at the origin.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}
variable {D₁ A₁ L₁ C : ℝ}

theorem P8.isometry (h8 : P8 a ε C) {R : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hsmall : C * R^((5:ℝ)/2) * ε ≤ 1) (hf : BallSupport f R) :
    MemLp (a.M plus f) 2 volume ∧
      |lpNorm (a.M plus f) 2 volume ^ 2 - ‖f.val‖ ^ 2| ≤
        3*C*R^((5:ℝ)/2)*ε * ‖f.val‖ ^ 2 := by
  let y := C * R^((5:ℝ)/2) * ε
  have he := h8.bound hR hf
  rw [extended,mul_right_comm C,← ofReal_norm,← ENNReal.ofReal_mul
    (by have := h8.nonneg; have := zero_lt_one.trans_le hR; positivity)] at he
  have hc : MemLp (a.M plus f - inverse f) 2 volume :=
    ⟨((a.M_continuous plus f).sub (inverse_spec f).1).aestronglyMeasurable,
      he.trans_lt ENNReal.ofReal_lt_top⟩
  have hm : MemLp (a.M plus f) 2 volume := by
    simpa only [sub_add_cancel] using hc.add (inverse_mem f)
  refine ⟨hm,?_⟩
  have hy : 0 ≤ y := by
    have := h8.nonneg
    have := zero_lt_one.trans_le hR
    unfold y
    positivity
  have hb : lpNorm (a.M plus f - inverse f) 2 volume ≤ y * ‖f.val‖ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [toReal_eLpNorm hc.1,ENNReal.toReal_ofReal (mul_nonneg hy (norm_nonneg _))] at h
  have h₁ := lpNorm_le_lpNorm_add_lpNorm_sub' (f := a.M plus f) (inverse_mem f)
    (by norm_num)
  have h₂ := lpNorm_le_lpNorm_add_lpNorm_sub (f := inverse f) hm (by norm_num)
  rw [inverse_norm] at h₁ h₂
  have hs : |lpNorm (a.M plus f) 2 volume - ‖f.val‖| ≤ y * ‖f.val‖ :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : lpNorm (a.M plus f) 2 volume + ‖f.val‖ ≤ 3 * ‖f.val‖ := by
    have hu : y * ‖f.val‖ ≤ ‖f.val‖ := mul_le_of_le_one_left (norm_nonneg _) hsmall
    linarith
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg lpNorm_nonneg (norm_nonneg _))]
  refine (mul_le_mul hl hs (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold y
  ring

theorem BallSupport.mono_radius {R S : ℝ} (hf : BallSupport f R) (h : R ≤ S) :
    BallSupport f S :=
  Filter.Eventually.mono hf fun _ he hx => he (h.trans_lt hx)

theorem ball_of_low_band (hB : 2 ≤ B) (hcut : Λ < P.cutoff L) (hf : f ∈ band Λ B) :
    BallSupport f (B * P.cutoff L) := by
  filter_upwards [hf] with ξ hξ hh
  exact hξ fun he => hh.not_ge (he.2.trans
    (mul_le_mul_of_nonneg_left hcut.le (by linarith)))

namespace Comparison
variable (hc : Comparison Q ε R₀ u)
include hc

theorem low_isometry (hB : 2 ≤ B) (h8 : P8 a ε C)
    (hsmall : C*(B*P.cutoff L)^((5:ℝ)/2)*ε ≤ 1)
    (hf : BallSupport f (B*P.cutoff L)) :
    MemLp (a.M plus f) 2 volume ∧
      |lpNorm (a.M plus f) 2 volume ^ 2 - ‖f.val‖ ^ 2| ≤
        bandRho P L Q ε B D₁ A₁ L₁ C * ‖f.val‖ ^ 2 := by
  obtain ⟨hm,he⟩ := h8.isometry ((by linarith : 1 ≤ B).trans (P.outer_radius L hB))
    hc.size.1.le hsmall hf
  exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end Comparison
end Curvature.Initial.ScalarAssembly
