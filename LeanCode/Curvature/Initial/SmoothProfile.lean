import Curvature.Initial.SmoothProfile.Uniform
import Curvature.Initial.ProfileNormalization

/-!
# Bounds for a smooth scalar profile

Lemma `st:scalar-assembly:selected-packet:words`. A single constant
bounds both sums in the statement as well as (S1) and (S3) for the
normalized symbol. The mixed Sobolev norm uses the entire angular
array and the leaf bound is the ordinary supremum over all levels.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal
open Sobolev (classicalGradient)

variable {P : Parameters} {ε C : ℝ} (D : Input P ε) (W : Word)

def leading : ℝ≥0∞ :=
  (⨆ w, ENNReal.ofReal (‖W.background w‖ + backgroundSize W w)) +
    ⨆ x, ⨆ w, ‖W.amplitude D plus (x,w)‖ₑ

def errors : ℝ≥0∞ :=
  (⨆ x, ⨆ w, ‖remainder D W x w‖ₑ) +
  (⨆ x, ⨆ w, ‖dr D W w x‖ₑ) +
  (⨆ w, DiagonalCaps.H1real (dr D W w)) +
  (⨆ w, eLpNorm (classicalGradient (spatial D W w)) 2 volume) +
  (⨆ w, eLpNorm (classicalGradient (spatial D W w)) 4 D.geometry.volumeG) +
  (⨆ w, D.geometry.traceSup w (classicalGradient (spatial D W w))) +
  (⨆ w, eLpNorm ((D.geometry.phase w).realSize (spatial D W w)) 2 D.geometry.volumeG)

namespace BoundsBeforeNormalization
variable {D W} (h : BoundsBeforeNormalization D W C)
include h

theorem leading_bound : leading D W ≤ ENNReal.ofReal (normalizedCost C * W.V ε) := by
  have hc := zero_lt_one.trans_le h.one
  have hv := D.small.1.trans_le (W.size D.small).1
  have hp := mul_pos hc hv
  refine le_trans (b := ENNReal.ofReal (C * W.V ε) + ENNReal.ofReal (C * W.V ε))
    (add_le_add (iSup_le (fun w => ENNReal.ofReal_le_ofReal (h.background w)))
      (iSup_le fun x => iSup_le fun w => ?_)) ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.value x w)
  rw [← ENNReal.ofReal_add hp.le hp.le]
  exact ENNReal.ofReal_le_ofReal (by unfold normalizedCost; linarith)

theorem errors_bound : errors D W ≤ ENNReal.ofReal (normalizedCost C * ε) := by
  have ha : (⨆ x, ⨆ w, ‖remainder D W x w‖ₑ) ≤ ENNReal.ofReal (C*ε) :=
    iSup_le fun x => iSup_le fun w => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h.low x w)
  have hb : (⨆ x, ⨆ w, ‖dr D W w x‖ₑ) ≤ ENNReal.ofReal (C*ε) :=
    iSup_le fun x => iSup_le fun w => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h.angular x w)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add ha hb) (iSup_le h.mixed)) (iSup_le h.two)) (iSup_le h.four))
    (iSup_le h.leaf)) (iSup_le h.hessian)).trans ?_
  rw [show normalizedCost C * ε = 64 * (C*ε) by unfold normalizedCost; ring,
    ENNReal.ofReal_mul (show (0:ℝ) ≤ 64 by norm_num)]
  refine le_trans (b := 7 * ENNReal.ofReal (C*ε)) (le_of_eq (by ring)) ?_
  exact mul_le_mul_left (by norm_num : (7:ℝ≥0∞) ≤ ENNReal.ofReal 64) _

end BoundsBeforeNormalization

theorem words_with_sums (P : Parameters) (W : Word) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ε : ℝ}, ∀ D : Input P ε, Sizes D W C ∧
      leading D W ≤ ENNReal.ofReal (C * W.V ε) ∧ errors D W ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨K,hK,h⟩ := before P W
  exact ⟨normalizedCost K,by unfold normalizedCost; linarith,fun D =>
    ⟨(h D).finish,(h D).leading_bound,(h D).errors_bound⟩⟩

theorem words (P : Parameters) (W : Word) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ε : ℝ}, ∀ D : Input P ε, Sizes D W C := by
  obtain ⟨C,hC,h⟩ := words_with_sums P W
  exact ⟨C,hC,fun D => (h D).1⟩

end Curvature.Initial.SmoothProfile
