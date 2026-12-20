import Curvature.Extension.Classical.Final.Tame.Inner
import Curvature.Extension.Classical.Final.Dyadic.Exterior
import Curvature.Extension.Classical.Boundary.Seed.Interpolation

/-!
# Joining the interior and exterior derivative estimates

The loss of weight on the bounded ball is at most 4^m. On its complement
a single inverse-square weight suffices. Both constants are chosen before
the field and input size.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Final

open Weighted Sobolev

def tailCost : ℝ := (eLpNorm (fun x : X ↦ (p x ^ (2:ℕ))⁻¹) 2 volume).toReal

theorem tailCost_nonneg : 0 ≤ tailCost := ENNReal.toReal_nonneg

def termCost (m : ℕ) (C C' : ℝ) : ℝ := 4^m * C + C' * tailCost

def tameConstant (m : ℕ) (C C' : ℝ) : ℝ :=
  1 + (Fintype.card (JetIndex (m+2)) + (Fintype.card (JetIndex (m+1)) : ℝ)) * termCost m C C'

theorem termCost_nonneg (m : ℕ) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    0 ≤ termCost m C C' :=
  add_nonneg (by positivity) (mul_nonneg hC' tailCost_nonneg)

theorem tameConstant_pos (m : ℕ) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    0 < tameConstant m C C' :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (termCost_nonneg m hC hC'))

variable {m s : ℕ} {ν : ℝ} {β : Weighted.Index} {C C' : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type} [Fintype ι] {L : Layout s ι} {f : X → E}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem split_norm {B : Set X} (hB : MeasurableSet B)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ≤ eLpNorm f 2 (volume.restrict B) +
      eLpNorm f 2 (volume.restrict Bᶜ) := by
  have he : B.indicator f + Bᶜ.indicator f = f := by
    funext x
    by_cases h : x ∈ B <;> simp [h]
  simpa only [he, eLpNorm_indicator_eq_eLpNorm_restrict hB,
    eLpNorm_indicator_eq_eLpNorm_restrict hB.compl] using
    eLpNorm_add_le (hf.indicator hB) (hf.indicator hB.compl) (by norm_num : (1:ℝ≥0∞) ≤ 2)

private theorem exterior_term (hf : ContDiff ℝ ∞ f)
    (d : Data) (m : ℕ) (hC' : 0 ≤ C')
    (he : ∀ x : X, 3 ≤ ‖x‖ →
      ‖multiplier ν β x • classicalPartial β f x‖ ≤ C' * d.δ.toReal * (p x ^ (2:ℕ))⁻¹) :
    eLpNorm (term ⊤ ν β f) 2 (volume.restrict (Weighted.ball 3 : Set X)ᶜ) ≤
      ENNReal.ofReal (C' * tailCost) * d.D m := by
  let μ := (volume : Measure X).restrict (Weighted.ball 3 : Set X)ᶜ
  have hw : derivative ⊤ β f =ᵐ[volume] classicalPartial β f :=
    Residual.on_volume (derivative_unique (hasWeakPartial_of_contDiffOn hf.contDiffOn β))
  have hh : ∀ᵐ x ∂μ, ‖term ⊤ ν β f x‖ ≤ C' * d.δ.toReal * ‖(p x ^ (2:ℕ))⁻¹‖ := by
    filter_upwards [ae_restrict_of_ae hw, ae_restrict_mem (Weighted.ball 3).isOpen.measurableSet.compl]
      with x hx hx'
    rw [term, hx, Real.norm_of_nonneg (by positivity)]
    exact he x (le_of_not_gt hx')
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 2).trans ?_
  have hi : eLpNorm (fun x : X ↦ (p x ^ (2:ℕ))⁻¹) 2 μ ≤ ENNReal.ofReal tailCost := by
    rw [tailCost, ENNReal.ofReal_toReal inverse_weight_mem.2.ne]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [ENNReal.ofReal_mul hC', ENNReal.ofReal_toReal d.δ_finite.ne,
    ENNReal.ofReal_mul hC', mul_right_comm]
  exact mul_le_mul (mul_le_mul_right hi _) (Boundary.δ_le_D d m) zero_le zero_le

theorem tame_sum (d : Data) (hf : ContDiff ℝ ∞ f) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (u : JetIndex m → Space L E ν)
    (hu : ∀ γ, classicalPartial γ.val f =ᵐ[volume] (u γ).repr)
    (hb : ∀ γ, ‖u γ‖ ≤ C * (d.D m).toReal)
    (he : ∀ β : JetIndex (m+s), ∀ x : X, 3 ≤ ‖x‖ →
      ‖multiplier ν β.val x • classicalPartial β.val f x‖ ≤ C' * d.δ.toReal * (p x ^ (2:ℕ))⁻¹) :
    multiNorm ⊤ (m+s) ν f ≤
      (Fintype.card (JetIndex (m+s)) : ℝ≥0∞) * (ENNReal.ofReal (termCost m C C') * d.D m) := by
  refine (sum_comparison _ _ _ _).1.trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  have hh := inner_term_bound hf u hu hb (Weighted.mem_indices.mp β.property)
  have ht := exterior_term hf d m hC' (he β)
  have hl := classical_localSobolev (s := m+s) (Ω := ⊤)
    ((hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn)
  have hm := term_measurable hl ν β
  rw [vol_top] at hm
  rw [termNorm, vol_top]
  refine (split_norm (Weighted.ball 3).isOpen.measurableSet hm).trans ((add_le_add hh ht).trans_eq ?_)
  rw [termCost, ENNReal.ofReal_add (by positivity) (mul_nonneg hC' tailCost_nonneg),
    add_mul, ← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ (4:ℝ)^m * C),
    ENNReal.ofReal_toReal (d.D_finite m).ne]

end Curvature.Extension.Classical.Final
