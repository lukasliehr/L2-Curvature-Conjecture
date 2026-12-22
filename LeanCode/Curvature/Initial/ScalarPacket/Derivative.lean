import Curvature.Initial.ScalarPacket.Amplitude

/-!
# Differentiating the primary profiles

The coordinate multiplier is contractive on the input. The
remaining product belongs to the fixed list of defect words.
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
open ScalarSigns (timesRadius)
open WordDerivatives (Bound C₀)
variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

theorem weaken {F : Space → ℂ} (h : Bound F K) (hk : K ≤ C) : Bound F C := by
  obtain ⟨G,hw,hh⟩ := h.gradient
  exact ⟨h.mem,h.one,G,hw,hh.trans hk⟩

theorem leading_bound (hK : 1 ≤ K) (hu : ∀ l : Label, Upper D l.word K)
    (hs : ∀ i : Label, Sizes D i.word C) (i : Primary) (j : Fin 3) (f : Bounds.D) :
    extended (D.phase.T plus (WordDerivatives.leading_bounded (hs (.main i)) j) f) ≤
      ENNReal.ofReal (2*K*i.word.V ε) * ‖f.val‖ₑ := by
  obtain ⟨l,hl,he⟩ := i.product_label j
  have hp := WordDerivatives.bounded (hs (.main i))
  have hb : Bounded (amplitude D (product i.word j)) := by
    rw [← he D]; exact WordDerivatives.bounded (hs l)
  have he' : l.word.V ε = ε := by rw [Word.V,hl]; exact pow_one _
  have ht := (hu l).bound
  rw [he D,he'] at ht
  obtain ⟨g,hg,hg'⟩ := coordinate j f
  have ha := (hu (.main i)).bound hp g
  have hc := ht hb f
  have hn := zero_le_one.trans hK
  have hv := (i.word.size D.small).1
  have hε := D.small.1
  have h₀ := D.small.1.trans_le hv
  have h₁ := mem_of_extended ENNReal.ofReal_lt_top ha
  have h₂ := mem_of_extended ENNReal.ofReal_lt_top hc
  rw [leading_split D i.word j _ hp hb hg']
  refine (eLpNorm_add_le h₁.1 h₂.1 (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    ((add_le_add (ha.trans (mul_le_mul_right hg _)) (hc.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hn)) _))).trans_eq ?_)
  rw [← add_mul,show (Label.main i).word = i.word from rfl,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,← mul_assoc]

def derivativeCost (K C : ℝ) := max K (√3 * (2*K + C₀*C))

theorem estimate_primary (hK : 1 ≤ K) (hu : ∀ l : Label, Upper D l.word K)
    (hs : ∀ i : Label, Sizes D i.word C) (i : Primary) (hb : Bounded (amplitude D i.word))
    (f : Bounds.D) :
    extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (derivativeCost K C * i.word.V ε) * ‖f.val‖ₑ ∧
    Bound (D.phase.T plus hb f) (derivativeCost K C * i.word.V ε * ‖(timesRadius f).val‖) := by
  have ha := (hu (.main i)).bound hb f
  have hv := (i.word.size D.small).1
  have hV := D.small.1.trans_le hv
  have hC := zero_le_one.trans (hs (.main i)).one
  have h₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hK' := zero_le_one.trans hK
  refine ⟨ha.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left ..) hV.le)) _),?_⟩
  have ht := WordDerivatives.estimate (hs (.main i)) f
    (mem_of_extended ENNReal.ofReal_lt_top ha) (by positivity : 0 ≤ 2*K*i.word.V ε)
    (fun j => leading_bound hK hu hs i j _)
  apply weaken ht
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hV.le)
  rw [mul_assoc (√3) (2*K+C₀*C),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hv (by positivity))) (Real.sqrt_nonneg _)

end Curvature.Initial.ScalarPacket
