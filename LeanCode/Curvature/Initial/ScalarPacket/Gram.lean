import Curvature.Initial.ScalarPacket.Upper
import Curvature.Initial.ScalarPacket.Hypotheses

/-!
# Identifying the scalar comparison at the upper-bound extension

Use the same separation and the same long-pair constant as for
the simultaneously bounded words. Only the scalar label needs a
lower estimate. The comparison holds for the exact plus integral.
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

variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

namespace Plan
variable (p : Plan P N) (hR : 1 ≤ R) (h : High P p.K p.B R)
    (D : Input P ε) (he : ε ≤ p.δ)

include h he

theorem scalar_long : P6 D.phase plus Symbol.one.bounded R := by
  have hb : Bounded (amplitude D one) := WordDerivatives.bounded (p.profiles scalarLabel D)
  have hh : P6 D.phase plus hb (R * (one.V ε)^2) := p.long h D he (.main .scalar) hb
  simp only [one_eq,one_size,one_pow,mul_one] at hh
  exact hh

include hR

theorem scalar_upper :
    (∀ f, extended (D.phase.M plus f) ≤ ENNReal.ofReal (upperCost p.B R) * ‖f.val‖ₑ) ∧
    ∃ U : Operator, Agrees D.phase plus Symbol.one.bounded U := by
  have hu : Upper D one (upperCost p.B R) := p.upper_bound hR h D he (.main .scalar)
  have hb := hu.bound
  have hh := hu.operator
  simp only [one_eq,one_size,mul_one] at hb hh
  obtain ⟨U,hU,_⟩ := hh Symbol.one.bounded
  exact ⟨hb Symbol.one.bounded,U,hU⟩

theorem scalar_gram {δ : ℝ} (hi : Isometry P N p.L (upperCost p.B R) p.A R δ)
    (hd : ε ≤ δ) (f : Bounds.D) :
    |lpNorm (D.phase.M plus f) 2 volume ^ 2 - ‖f.val‖^2| ≤ 1/4*‖f.val‖^2 := by
  obtain ⟨hb,U,hU⟩ := p.scalar_upper hR h D he
  obtain ⟨h₂,h₃⟩ := p.constant_tests D he
  have hm : D.phase.M plus f =ᵐ[volume] U f.val := (hU f).symm
  rw [← toReal_eLpNorm ((Lp.memLp _).ae_eq hm.symm).1,eLpNorm_congr_ae hm,← Lp.norm_def]
  refine hi D hd h₂ h₃ (p.scalar_long h D he) hb (fun j => ?_) U hU f.val
  · have hv : Upper D (defect j) (upperCost p.B R) :=
      p.upper_bound hR h D he (.main (.spatial j))
    simpa only [defect_size] using hv.bound

end Plan

theorem uniform_upper (hf : ∀ W, FarPacket.Statement P W N 2)
    (hH : HighSupply P) (hI : IsometrySupply P N) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ δ ∈ Ioc (0:ℝ) P.ε₀, ∀ {ε : ℝ} (D : Input P ε), ε ≤ δ →
      (∀ i : Label, Upper D i.word K) ∧
      ∀ f : Bounds.D, |lpNorm (D.phase.M plus f) 2 volume ^ 2 - ‖f.val‖^2| ≤ 1/4*‖f.val‖^2 := by
  obtain ⟨p⟩ := plan hf
  obtain ⟨R,hR,h⟩ := hH p.K_one p.B_one
  have hu := upperCost_one p.B_one hR
  obtain ⟨δ,hd,hi⟩ := hI hu p.A_one hR p.valid
  exact ⟨_,hu,min p.δ δ,⟨lt_min p.threshold.1 hd,(min_le_left ..).trans p.threshold.2⟩,
    fun D he => ⟨p.upper_bound hR h D (le_min_iff.mp he).1,
      p.scalar_gram hR h D (le_min_iff.mp he).1 hi (le_min_iff.mp he).2⟩⟩

end Curvature.Initial.ScalarPacket
