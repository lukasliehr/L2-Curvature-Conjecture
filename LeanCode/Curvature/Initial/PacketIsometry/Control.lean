import Curvature.Initial.ScalarPacket.Basic
import Curvature.Initial.Antipodal

/-!
# Opposite angular patches at the original separation

Use the full-space synthesis estimates on each restricted input.
The same three defect profiles give the lower-ball separation estimate.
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

open ScalarAssembly (pair)
open ScalarPacket (defect defect_eq)

def oppositeCost (N : Partitions) (K : ℝ) :=
  6 * (2:ℝ)^2 * (N.N:ℝ)^2 * K * K

theorem opposite_nonneg (N : Partitions) (hK : 1 ≤ K) : 0 ≤ oppositeCost N K := by
  unfold oppositeCost
  positivity

theorem separated_le (N : Partitions) (hK : 1 ≤ K) :
    18 * N.N * K * K ≤ oppositeCost N K := by
  have hn : (1:ℝ) ≤ N.N := by exact_mod_cast N.positive
  have hk := zero_le_one.trans hK
  unfold oppositeCost
  gcongr <;> nlinarith

def Controls (D : Input P ε) (K : ℝ) :=
  ∀ f : Bounds.D, Antipodal.Control D.phase D.comparison.affine K K ε f

theorem controls (D : Input P ε)
    (h : ∀ f, extended (D.phase.M plus f) ≤ ENNReal.ofReal K * ‖f.val‖ₑ)
    (herr : ∀ j, ∀ hb : Bounded (amplitude D (defect j)), ∀ f,
      extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (K*ε) * ‖f.val‖ₑ) :
    Controls D K := by
  intro f
  refine ⟨h f,fun j => ?_⟩
  have he : amplitude D (defect j) = Antipodal.defect D.u j := funext (defect_eq D j)
  have hc := herr j
  rw [he] at hc
  exact hc _ f

theorem main (N : Partitions) (hK : 1 ≤ K) (h : Controls D K) :
    P1 D.phase plus Symbol.one.bounded N 2 K :=
  ⟨le_rfl,zero_le_one.trans hK,fun {_} _ _ {f} _ _ => (h f).main⟩

theorem opposite (N : Partitions) (hK : 1 ≤ K) (h : Controls D K) :
    P4 D.phase N 2 (oppositeCost N K * ε) :=
  Antipodal.p4 (ha := D.comparison.affine) N le_rfl (zero_le_one.trans hK)
    (zero_le_one.trans hK) D.size.1.le fun {_} _ {f} _ => h f

theorem separated (N : Partitions) (hK : 1 ≤ K) (h : Controls D K) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) {v w : Bounds.D}
    (hv : ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc Λ (2*Λ) → v.val ξ = 0)
    (hw : BallSupport w (Λ/2)) :
    ‖pair (D.phase.M plus v) (D.phase.M plus w)‖ ≤
      oppositeCost N K * ε * ‖v.val‖ * ‖w.val‖ := by
  have hk := zero_le_one.trans hK
  exact (Antipodal.separated N hk hk D.size.1.le h hΛ hv hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (separated_le N hK) D.size.1.le)
      (norm_nonneg _)) (norm_nonneg _))

end Curvature.Initial.PacketIsometry
