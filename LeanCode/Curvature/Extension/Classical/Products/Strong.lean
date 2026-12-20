import Curvature.Extension.Classical.Products.Plus

/-!
# Enhanced quadratic product estimates

Lemma 42.5, `st:classical-extension:map`. The two products containing
no higher derivatives admit a stronger weight at output order zero.
Retaining that weight gives the L² part of the enhanced size. Pairing
the two original zeroth slots by Hölder gives the L¹ part.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem zeroth_partial_le [CompleteSpace E] {s : ℕ} {ν : ℝ} (u : Ordered E s ν) :
    eLpNorm (fun x => multiplier ν 0 x • u.repr x) 2 volume ≤ ENNReal.ofReal ‖u‖ := by
  let i := sortedWord (zeroIndex s)
  have he : ⇑(u.val i) =ᵐ[vol ⊤] fun x => multiplier ν 0 x • u.repr x := by
    refine (u.entry_ae i).trans ?_
    have hi : ((orderedLayout s).idx i).val = 0 := by
      change (toIndex (sortedWord _)).val = _
      rw [toIndex_sortedWord, zeroIndex_val]
    exact .of_forall fun x => by rw [term, hi, derivative_zero]
  rw [← vol_top, ← eLpNorm_congr_ae he]
  exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u.val i))).symm.trans_le
    (ENNReal.ofReal_le_ofReal (by rw [← Lp.norm_def]; exact PiLp.norm_apply_le _ _))

theorem zeroth_measurable [CompleteSpace E] {s : ℕ} {ν : ℝ} (u : Ordered E s ν) :
    AEStronglyMeasurable (fun x => multiplier ν 0 x • u.repr x) volume :=
  (continuous_multiplier ν 0).aestronglyMeasurable.smul u.repr_measurable

private def tightTT : ScalarProduct 1 1 0 (-3/2) (-3/2) (-3) :=
  ScalarProduct.relax (γ := -3/2 + -3/2)
    ⟨productConstant _ _, productConstant_lt_top _ _, fun hf hg => hf.one_mul_one hg⟩
    (by norm_num)

private def tightAZ : ScalarProduct 2 0 0 (-1/2) (-5/2) (-3) :=
  ScalarProduct.relax (γ := -1/2 + -5/2)
    ⟨pointConstant _, pointConstant_lt_top _, fun hf hg => hf.mul_two_zero hg⟩ (by norm_num)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace G]
    {r s : ℕ} {α β : ℝ}

private theorem bound_exists {V W D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (S : V →L[ℝ] W →L[ℝ] D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, ‖S u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ⟨‖S‖, norm_nonneg S, S.le_opNorm₂⟩

private theorem plus_product_bound
    (S : Ordered E r α →L[ℝ] Ordered F s β →L[ℝ] Ordered G 0 (-3))
    {C : ℝ} (hc : 0 ≤ C) (hbound : ∀ u v, ‖S u v‖ ≤ C * ‖u‖ * ‖v‖)
    (B : E →L[ℝ] F →L[ℝ] G) (u : Ordered E r α) (v : Ordered F s β) (w : Z G)
    (huv : ∀ x, multiplier α 0 x * multiplier β 0 x = 1)
    (hS : (S u v).repr =ᵐ[volume] fun x => B (u.repr x) (v.repr x))
    (hw : w.repr =ᵐ[volume] fun x => B (u.repr x) (v.repr x)) :
    plus w ≤ ENNReal.ofReal (‖B‖ + C) * ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖v‖ := by
  haveI : ENNReal.HolderTriple 2 2 1 := ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  rw [plus, zPlusNorm, ENNReal.ofReal_add (norm_nonneg B) hc, add_mul,
    add_mul]
  apply add_le_add
  · have hb : ∀ᵐ x ∂volume, ‖w.repr x‖ ≤ ‖B‖ *
        ‖multiplier α 0 x • u.repr x‖ * ‖multiplier β 0 x • v.repr x‖ := by
      filter_upwards [hw] with x hx
      rw [hx, norm_smul, norm_smul, Real.norm_of_nonneg (multiplier_pos _ _ _).le,
        Real.norm_of_nonneg (multiplier_pos _ _ _).le]
      refine (B.le_opNorm₂ _ _).trans_eq ?_
      calc
        _ = (multiplier α 0 x * multiplier β 0 x) * (‖B‖ * ‖u.repr x‖ * ‖v.repr x‖) :=
          by rw [huv, one_mul]
        _ = _ := by ring
    exact (eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) (r := 1)
      (zeroth_measurable u) (zeroth_measurable v) (norm_nonneg B) hb).trans
      (mul_le_mul' (mul_le_mul_right (zeroth_partial_le u) _) (zeroth_partial_le v))
  · have he : (fun x => p x ^ (3 / 2 : ℝ) • w.repr x) =ᵐ[volume]
        fun x => multiplier (-3) 0 x • (S u v).repr x := by
      filter_upwards [hw, hS] with x hx hy
      rw [hx, hy, multiplier, show exponent (-3) 0 = 3 / 2 by norm_num [exponent]]
    rw [eLpNorm_congr_ae he, ← norm_ordered_zero, ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_mul (mul_nonneg hc (norm_nonneg u))]
    exact ENNReal.ofReal_le_ofReal (hbound u v)

theorem plus_mulAZ (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : A E) (v : Z F),
      plus (mulAZ B u v) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖v‖ := by
  obtain ⟨C, hc, hbound⟩ := bound_exists (V := A E) (W := Z F) (D := Ordered G 0 (-3))
    (tightAZ.lift B)
  refine ⟨‖B‖ + C, add_nonneg (norm_nonneg B) hc, fun u v =>
    plus_product_bound (tightAZ.lift B) hc hbound B u v _ ?_ (tightAZ.lift_repr B u v) (mulAZ_repr B u v)⟩
  intro x
  rw [multiplier_A, multiplier_Z, inv_mul_cancel₀ (p_pos _).ne']

theorem plus_mulTT (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : T E) (v : T F),
      plus (mulTT B u v) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖v‖ := by
  obtain ⟨C, hc, hbound⟩ := bound_exists (V := T E) (W := T F) (D := Ordered G 0 (-3))
    (tightTT.lift B)
  refine ⟨‖B‖ + C, add_nonneg (norm_nonneg B) hc, fun u v =>
    plus_product_bound (tightTT.lift B) hc hbound B u v _ ?_ (tightTT.lift_repr B u v) (mulTT_repr B u v)⟩
  intro x
  rw [multiplier_T, one_mul]

theorem plus_mulAPlus (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : A E) (v : Z F),
      plus (mulAZ B u v) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ * plus v := by
  have hc := mul_nonneg (norm_nonneg B) Residual.supConstant_pos.le
  refine ⟨_, hc, fun u v => ?_⟩
  rw [← ENNReal.ofReal_mul hc]
  exact mulAPlus_bound B u v

end Curvature.Extension.Classical
