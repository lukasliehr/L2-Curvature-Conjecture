import Curvature.Initial.ScalarPacket.Basic
import Curvature.Initial.FarPacket.Low

/-!
# The scalar compact defect with unit background

For the packet comparison the remainder of the amplitude is identically
zero. Only the phase part of the compact defect remains, so the estimate
is linear in ε on every frequency ball, including the origin.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PacketIsometry
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (Bounded)
open ScalarAssembly (Partitions band BallSupport extended P1 P2 P3 P4 P6 P8 Symbol)
open GlobalGram (Operator Agrees)
open Optical.NormalData (plus)
open WordDerivatives (amplitude)
open Differentiate (normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε K A R : ℝ} {D : Input P ε} {N : Partitions} {L : ℕ}

def hsCost (P : Parameters) :=
  normalization * √(4*π * volume.real CompactDefect.K) * (3 * P.C) / √5

theorem hs_nonneg (P : Parameters) : 0 ≤ hsCost P := by
  have hp := P.pos
  have hn := ScalarAssembly.normalization_pos
  unfold hsCost
  positivity

def datum (D : Input P ε) : CompactDefect.Data where
  p := D.u
  b₀ := fun _ => 1
  r := fun _ => 0
  Q := 3 * P.C * ε
  phase := D.phase.smooth.continuous.measurable
  background := Symbol.one.bounded
  error := ⟨measurable_const,0,le_rfl,fun _ => norm_zero.le⟩
  affine x hx w := sub_eq_zero.mp (D.comparison.affine x
    (le_of_not_gt fun h => hx (mem_closedBall_zero_iff.mpr h.le)) w)
  off _ _ _ := rfl
  close := FarPacket.close D

theorem output (D : Input P ε) (f : Bounds.D) :
    D.phase.M plus f = (datum D).T f := by
  change Bounds.integral (Inversion.p D.u plus) Symbol.one.value f.val =
    Bounds.integral D.u (datum D).symbol f.val
  rw [Inversion.p,Optical.NormalData.signed_plus]
  have he : (datum D).symbol = Symbol.one.value :=
    funext fun _ => add_zero (1:ℂ)
  rw [he]

theorem background (D : Input P ε) (f : Bounds.D) : (datum D).mul f = f := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(datum D).mul_ae f] with ξ h
  exact h.trans (one_mul _)

theorem compact_cost (D : Input P ε) {B : ℝ} (hb : 1 ≤ B) :
    (datum D).cost B ≤ hsCost P * ε * B^((5:ℝ)/2) := by
  have hh : (datum D).backgroundNorm ≤ 1 := by
    have hu : eLpNorm (datum D).b₀ ⊤ Angular.σ ≤ ENNReal.ofReal 1 :=
      by
        rw [eLpNorm_exponent_top]
        exact eLpNormEssSup_le_of_ae_bound (.of_forall fun _ => norm_one.le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (by simp)
  have hz : (datum D).remainderNorm = 0 := by
    change (eLpNorm (0 : Space × Sphere → ℂ) ⊤ (volume.prod Angular.σ)).toReal = 0
    rw [eLpNorm_zero,ENNReal.toReal_zero]
  have hn := ScalarAssembly.normalization_pos
  have hp := P.pos
  have hε := D.size.1
  have hB := zero_lt_one.trans_le hb
  rw [CompactDefect.Data.cost,hz,mul_zero,zero_div,zero_add]
  change normalization * _ * (B^((5:ℝ)/2) * (datum D).backgroundNorm * (3*P.C*ε) / √5) ≤ _
  refine le_trans (b := normalization * √(4*π * volume.real CompactDefect.K) *
    (B^((5:ℝ)/2) * 1 * (3*P.C*ε) / √5)) ?_ ?_
  · gcongr
  exact le_of_eq (by unfold hsCost; ring)

theorem p8 (D : Input P ε) : P8 D.phase ε (hsCost P) := by
  refine ⟨hs_nonneg _,?_⟩
  intro B hB f hf
  have he := ((datum D).bound (zero_lt_one.trans_le hB) hf).2.1
  rw [background,← output] at he
  exact he.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (compact_cost D hB)) _)

end Curvature.Initial.PacketIsometry
