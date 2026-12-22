import Curvature.Initial.ProfileNormalization.Projection

/-!
# The value and angular tests of the normalized symbol

Lemma `st:scalar-assembly:selected-packet:words`. The two angular
slots are estimated together. The remainder is divided by the same
positive size as the background, using ε ≤ V in both index cases.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open StructuredSymbol (Symbol S1 S3 gradientSize mixedSize)
open CapArea (frame)
open Sobolev (classicalGradient Gradient Hs axis)
open Optical.NormalData (plus)
open AngularChain (d)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

namespace BoundsBeforeNormalization
variable {P : Parameters} {ε C : ℝ} {D : Input P ε} {W : Word}
    (h : BoundsBeforeNormalization D W C)

include h

theorem background_size (w : Sphere) :
    h.symbol.backgroundSize w = (W.V ε)⁻¹ * backgroundSize W w := by
  have hv := posV D W
  rw [Symbol.backgroundSize,backgroundSize,← Real.sqrt_sq (inv_nonneg.mpr hv.le),
    ← Real.sqrt_mul (sq_nonneg _),Finset.mul_sum]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [show h.symbol.background = fun z => changeScale (W.V ε) (W.background z) from rfl,
    changeScale_angular h.regular_background,changeScale_norm hv,mul_pow,Real.norm_eq_abs,sq_abs]

theorem background_test (w : Sphere) :
    ‖h.symbol.background w‖ₑ + ENNReal.ofReal (h.symbol.backgroundSize w) ≤ ENNReal.ofReal C := by
  have hv := posV D W
  have hp : 0 ≤ backgroundSize W w := Real.sqrt_nonneg _
  rw [← ofReal_norm,h.background_size,← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ‖changeScale (W.V ε) (W.background w)‖ + _ ≤ _
  rw [changeScale_norm hv,← mul_add,← div_eq_inv_mul,div_le_iff₀ hv]
  exact h.background w

theorem size_one : S1 D.geometry h.symbol (normalizedCost C) := by
  intro w
  have hv := posV D W
  have hc := zero_lt_one.trans_le h.one
  have hb : C * ε / W.V ε ≤ C := (div_le_iff₀ hv).mpr
    (mul_le_mul_of_nonneg_left (W.size D.small).1 hc.le)
  choose u hu hn using h.slot_class w
  have hsum : √(∑ i, ‖u i‖^2) ≤ 2 * C := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine le_trans (b := ∑ _ : Fin 2, (C:ℝ)^2)
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((hn i).trans hb) _) ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    nlinarith [sq_nonneg C]
  have hr : eLpNorm (h.symbol.r w) ⊤ D.geometry.volumeG ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards with x
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    change ‖changeScale (W.V ε) (remainder D W x w)‖ ≤ _
    rw [changeScale_norm hv,← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (h.low x w) hv.le).trans hb
  refine ⟨u,hu,(add_le_add (add_le_add (h.background_test w) hr)
    (ENNReal.ofReal_le_ofReal hsum)).trans ?_⟩
  rw [← ENNReal.ofReal_add hc.le hc.le,← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by unfold normalizedCost; linarith)

end BoundsBeforeNormalization
end Curvature.Initial.SmoothProfile
