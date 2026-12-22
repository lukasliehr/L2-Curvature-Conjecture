import Curvature.Initial.PacketIsometry.Budget
import Curvature.Initial.ScalarPacket.Labels

/-!
# A uniform lower Gram bound for the scalar packet

Use the same partition, separation and long-range constant as in the
upper bound. All bands and the ball at zero use a common comparison
error. Uniqueness identifies the isometry estimate with the previously
constructed synthesis extension.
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

open ScalarPacket (Isometry)

theorem gram (hK : 1 ≤ K) (hA : 1 ≤ A) {J : ℕ} (D : Input P ε)
    (hs : ε ≤ threshold J (rate P N L K A))
    (h₂ : P2 D.phase plus Symbol.one.bounded N 2 L (A*ε))
    (h₃ : P3 D.phase plus Symbol.one.bounded N 2 L (A*ε))
    (h₆ : P6 D.phase plus Symbol.one.bounded R)
    (hc : Controls D K) :
    GlobalGram.Conclusion D.phase plus Symbol.one.bounded J 1 (rate P N L K A * ε) R := by
  have he := D.size.1.le
  have hpos := rate_pos P N L hK hA
  have ht := small hpos he hs
  obtain ⟨hl,hh,hρ⟩ := rate_bounds P N L hK hA
  have hsmall : hsCost P * (2 * N.cutoff L)^((5:ℝ)/2) * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hh he).trans ht.1
  have h₁ := main N hK hc
  have h₄ := opposite N hK hc
  have h₈ := p8 D
  refine GlobalGram.global_gram h₆ J zero_le_one (mul_nonneg hpos.le he) ?_ ?_ ?_
  · intro Λ hΛ f hf
    rw [one_mul]
    exact (D.comparison.band_isometry h₁ h₂ h₃ h₄ h₈ hsmall hΛ hf).2.trans
      (mul_le_mul_of_nonneg_right (hρ _ he) (sq_nonneg _))
  · intro f hf
    rw [one_mul]
    exact (D.comparison.ball_isometry h₁ h₂ h₃ h₄ h₈ hsmall hf).2.trans
      (mul_le_mul_of_nonneg_right (hρ _ he) (sq_nonneg _))
  intro _ Λ hΛ v w hv hw
  exact (separated N hK hc hΛ hv hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl he) (norm_nonneg _)) (norm_nonneg _))

theorem comparison (P : Parameters) (N : Partitions) {K A R : ℝ} {L : ℕ}
    (hK : 1 ≤ K) (hA : 1 ≤ A) (_hR : 1 ≤ R) (_hL : N.valid L) :
    ∃ δ > 0, Isometry P N L K A R δ := by
  obtain ⟨J,_,hJ⟩ := window R
  have hpos := rate_pos P N L hK hA
  refine ⟨threshold J (rate P N L K A),threshold_pos J hpos,?_⟩
  intro ε D hs h₂ h₃ h₆ h herr U hu f
  obtain ⟨S,_,hS,hg⟩ := gram hK hA D hs h₂ h₃ h₆ (controls D h herr)
  have he : GlobalGram.coarse J (rate P N L K A * ε) R ≤ 1/4 :=
    (add_le_add (small hpos D.size.1.le hs).2 hJ).trans_eq (by norm_num)
  rw [hS U hu]
  have hb := hg.gram f
  rw [one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

end Curvature.Initial.PacketIsometry
