import Curvature.Initial.ScalarPacket.Plan

/-!
# Dyadic upper estimate for each of the fourteen labels

Apply the global Gram theorem at zero shift. No lower-ball
cross-term estimate is required at this step. Keep the same
extension for the later comparison at shift one.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarPacket
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (Profile State Bounded)
open ScalarAssembly (Partitions band BallSupport extended P1 P2 P3 P5 P6 Symbol)
open GlobalGram (Operator Agrees)
open SmoothProfile (Sizes)
open Optical.NormalData (plus minus)
open WordDerivatives (amplitude)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open ScalarAssembly (mem_of_extended)
open GlobalGram (global_gram)

variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

def upperCost (B R : ℝ) := √(B^2 + 24 * R)

theorem upperCost_one (_hb : 1 ≤ B) (hr : 1 ≤ R) : 1 ≤ upperCost B R :=
  Real.one_le_sqrt.mpr (by nlinarith)

structure Upper (D : Input P ε) (W : Word) (K : ℝ) : Prop where
  bound : ∀ hb : Bounded (amplitude D W), ∀ f : Bounds.D,
    extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (K*W.V ε) * ‖f.val‖ₑ
  operator : ∀ hb : Bounded (amplitude D W),
    ∃ U : Operator, Agrees D.phase plus hb U ∧
      (∀ S : Operator, Agrees D.phase plus hb S → S = U) ∧
      ∀ f, ‖U f‖ ≤ K * W.V ε * ‖f‖

theorem upper (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h : Band D W B)
    (hl : ∀ hb : Bounded (amplitude D W), P6 D.phase plus hb (R * (W.V ε)^2)) :
    Upper D W (upperCost B R) := by
  let V := W.V ε
  have hv : 0 ≤ V := D.small.1.le.trans (W.size D.small).1
  have hb := zero_le_one.trans hB
  have hr := zero_le_one.trans hR
  have hp := zero_le_one.trans (upperCost_one hB hR)
  have he (ha : Bounded (amplitude D W)) (f : Bounds.D)
      (hf : extended (D.phase.T plus ha f) ≤ ENNReal.ofReal (B*V) * ‖f.val‖ₑ) :
      |lpNorm (D.phase.T plus ha f) 2 volume ^ 2 - 0 * ‖f.val‖^2| ≤ (B*V)^2 * ‖f.val‖^2 := by
    have hm := mem_of_extended ENNReal.ofReal_lt_top hf
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) hf
    rw [extended,toReal_eLpNorm hm.1,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      toReal_enorm] at ht
    rw [zero_mul,sub_zero,abs_of_nonneg (sq_nonneg _),← mul_pow]
    exact pow_le_pow_left₀ lpNorm_nonneg ht 2
  have hop (ha : Bounded (amplitude D W)) :
      ∃ U : Operator, Agrees D.phase plus ha U ∧
        (∀ S : Operator, Agrees D.phase plus ha S → S = U) ∧
        ∀ f, ‖U f‖ ≤ upperCost B R * V * ‖f‖ := by
    obtain ⟨U,hu,hU,hh⟩ := global_gram (hl ha) 0 (le_refl (0:ℝ)) (sq_nonneg (B*V))
      (fun {_} hΛ {_} hf => he ha _ (h.band ha hΛ hf))
      (fun {_} hf => he ha _ (h.ball ha hf)) (fun h => False.elim (by omega))
    refine ⟨U,hu,hU,fun f => le_of_sq_le_sq ?_ (by positivity)⟩
    have ht := hh.gram f
    rw [zero_mul,sub_zero,abs_of_nonneg (sq_nonneg _),GlobalGram.coarse] at ht
    refine ht.trans_eq ?_
    rw [mul_pow,mul_pow,mul_pow,upperCost,Real.sq_sqrt (by positivity)]
    unfold V
    simp only [Nat.cast_zero,mul_zero,zero_add,pow_zero,inv_one,mul_one]
    ring
  refine ⟨fun ha f => ?_,hop⟩
  obtain ⟨U,hu,_,hh⟩ := hop ha
  rw [extended,← eLpNorm_congr_ae (hu f),← Lp.enorm_def,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (mul_nonneg hp hv)]
  exact ENNReal.ofReal_le_ofReal (hh _)

namespace Plan
variable (p : Plan P N)

theorem upper_bound (hR : 1 ≤ R) (h : High P p.K p.B R) (D : Input P ε)
    (he : ε ≤ p.δ) (l : Label) : Upper D l.word (upperCost p.B R) :=
  upper p.B_one hR (p.bands (.base l) D he) (p.long h D he l)

end Plan

end Curvature.Initial.ScalarPacket
