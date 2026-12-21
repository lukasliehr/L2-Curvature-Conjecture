import Curvature.Initial.Annulus.Preparation.Ordered
import Curvature.Initial.ScalarImplicit.Background
import Curvature.Initial.Annulus.Auxiliary.Result

/-!
# A single low constant in Cartesian and geometric norms

For Lemma 45.2 (`st:initial-cont:normalized-preparation`), use
the factor √2 only once in the sum of all the terms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Annulus.Preparation

open Extension.Classical (X Matrix3)
open Parabolic.Graph (Field)
open Continuity (orderedNorm geometricNorm Prepared)

def sup (g : Field) := eLpNorm (fun x => g x - 1) ⊤ volume

def low (g k : Field) := sup g + Weighted.unweightedNorm ⊤ 2 (fun x => g x - 1) + geometricNorm g k

theorem entry (G : Matrix3) (i j : Fin 3) : |G i j| ≤ ‖G‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun a => (G i a)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun b => ∑ a, (G b a)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem sup_bound {g : Field} {B : ℝ} (hg : ContDiff ℝ ∞ g) (hB : 0 ≤ B)
    (hb : sup g ≤ ENNReal.ofReal B) (x : X) : ‖g x - 1‖ ≤ B := by
  have he : ∀ᵐ y ∂volume, ‖g y - 1‖ₑ ≤ sup g := by
    rw [sup,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
    exact ENNReal.ae_le_essSup _
  refine Initial.continuous_bound (μ := volume) (hg.continuous.sub continuous_const).norm ?_ x
  filter_upwards [he] with y hy
  simpa only [toReal_enorm,Pi.sub_apply] using ENNReal.toReal_le_of_le_ofReal hB (hy.trans hb)

theorem factor_one : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)

variable {CD CH C ε : ℝ} {L : ℕ → ℝ} {h l g k : Field}

theorem combined (hg : ContDiff ℝ ∞ g) (hb : low g k ≤ ENNReal.ofReal (C * ε)) :
    orderedNorm g + geometricNorm g k ≤ ENNReal.ofReal (√2 * C * ε) := by
  rw [mul_assoc,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine le_trans ?_ (mul_le_mul_right hb _)
  rw [low,mul_add]
  exact add_le_add ((ordered_bound hg).trans
    (mul_le_mul_right le_add_self _)) (le_mul_of_one_le_left' (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal factor_one))

theorem prepared (H : Auxiliary.Result CD CH ε L h l g k)
    (hc : 1 ≤ C) (he : 0 < ε) (hu : ε ≤ 1)
    (ht : ε ≤ Parabolic.Continuation.Threshold.ε / (3*√2*C))
    (hb : low g k ≤ ENNReal.ofReal (C * ε)) :
    Prepared (√2*C) ε g k := by
  have hh := combined H.data.metric hb
  have hl : sup g ≤ ENNReal.ofReal (C * ε) := (le_self_add.trans le_self_add).trans hb
  have hp := zero_lt_one.trans_le hc
  refine ⟨H.data,one_le_mul_of_one_le_of_one_le factor_one hc,he,hu,?_,?_,
    le_self_add.trans hh,le_add_self.trans hh⟩
  · rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity)).mp ht
  intro x i j
  refine (entry _ i j).trans ((sup_bound H.data.metric (by positivity) hl x).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le factor_one) he.le

end Curvature.Initial.Annulus.Preparation
