import Curvature.Regional.Norms
import Curvature.Regional.Atoms

/-!
# The nine regional multipliers

In `st:global-maximal:regional-estimate`, a column is a signed sum
of pressure entries divided by the observer length. Lean's real
division by zero gives precisely the prescribed zero value. No
representative of the tensor is required off the compact region.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration DivCurl
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} {R : UnitSlab terminal} {D : Set R.M} {W : Field R 4}

theorem continuous_q (hw : ContinuousFieldOn R W D) (a b c d : Slot) :
    ContinuousOn (fun p => q R W p a b c d) D := by
  let U := fun p => Bel.entries (R.C.frame p) (W p)
  have he (p) : q R W p = Bel.quadratic (U p) (WeylArray.leftDual (U p)) := by
    letI := tangent_finite A p
    have hb : Observer.LorentzFrame (R.C.metric.flat p).toLinearMap (R.C.frame p) 0 :=
      R.C.orthonormal p
    rw [q,Bel.Q_frame _ hb,Bel.entries_leftDual hb rfl]
  have hu (i j k l) : ContinuousOn (fun p => U p i j k l) D := hw ![i,j,k,l]
  have hv (i j k l) : ContinuousOn (fun p => WeylArray.leftDual (U p) i j k l) D := by
    simp only [WeylArray.leftDual_apply]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun _ _ =>
      continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul (hu _ _ _ _))
  simp only [he,Bel.quadratic,Pi.add_apply,Bel.part]
  exact (continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
      (continuousOn_const.mul (hu _ _ _ _)).mul (hu _ _ _ _)).add
    (continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
      (continuousOn_const.mul (hv _ _ _ _)).mul (hv _ _ _ _))

theorem block_entry_le (K : Block) (i j : Spatial) : |K i j| ≤ blockNorm K := by
  apply le_of_sq_le_sq _ (blockNorm_nonneg _)
  rw [sq_abs,blockNorm_sq]
  exact (Finset.single_le_sum (f := fun l => K i l ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, K k l ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

def numerator (K : Block) (a i m : Spatial) :=
  ∑ j, WeylArray.epsilon j m a * K j i

theorem numerator_bound (K : Block) (a i m : Spatial) :
    |numerator K a i m| ≤ 3 * blockNorm K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Spatial, blockNorm K := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      have h : |WeylArray.epsilon j m a| ≤ 1 := by unfold WeylArray.epsilon; split_ifs <;> norm_num
      exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (block_entry_le _ _ _)
    _ = _ := by simp [Spatial]

def coeff (R : UnitSlab terminal) (W : Field R 4) (a i : Spatial) (k : Slot) (p : R.M) : ℝ :=
  Fin.cases 0 (fun m => numerator (block R W p) a i m / length R W p) k

theorem coeff_zero (a i : Spatial) (p : R.M) : coeff R W a i 0 p = 0 := rfl
theorem coeff_succ (a i m : Spatial) (p : R.M) :
    coeff R W a i m.succ p = numerator (block R W p) a i m / length R W p := rfl

theorem restore (a i m : Spatial) {p : R.M} (hw : Weyl R p (W p)) :
    length R W p * coeff R W a i m.succ p = numerator (block R W p) a i m := by
  rw [coeff_succ]
  by_cases hn : length R W p = 0
  · have hh := (numerator_bound (block R W p) a i m).trans
      (mul_le_mul_of_nonneg_left (symmetric_bound R W p hw).2 (by norm_num))
    rw [hn] at hh
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,abs_nonpos_iff] at hh
    rw [hh,zero_div,mul_zero]
  · exact mul_div_cancel₀ _ hn

theorem coeff_measurable (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D)
    (a i : Spatial) (k : Slot) : Measurable (D.indicator (coeff R W a i k)) := by
  induction k using Fin.cases with
  | zero => exact measurable_const.indicator hd
  | succ m =>
    have hv : ContinuousOn (fun p => numerator (block R W p) a i m) D :=
      continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul (continuous_q hw j.succ i.succ 0 0)
    have he : D.indicator (coeff R W a i m.succ) =
        (fun p => D.indicator (fun z => numerator (block R W z) a i m) p /
          D.indicator (length R W) p) := by
      funext p
      by_cases hp : p ∈ D <;> simp [hp,coeff_succ]
    rw [he]
    exact (measurable_mask hd hv).div (measurable_mask hd hw.norm)

theorem coeff_bounded (hw : ContinuousFieldOn R W D) (hd : IsCompact D)
    (hW : ∀ p ∈ D, Weyl R p (W p)) (a i : Spatial) (k : Slot) :
    ∃ K : ℝ, ∀ p ∈ D, ‖coeff R W a i k p‖ ≤ K := by
  obtain ⟨K,hK⟩ := hd.exists_bound_of_continuousOn hw.norm
  refine ⟨3 * pressureConstant * K,fun p hp => ?_⟩
  have hn := length_nonneg R W p
  have hu : 0 ≤ K := (norm_nonneg _).trans (hK p hp)
  have hc := pressureConstant_nonneg
  induction k using Fin.cases
  · rw [coeff_zero,norm_zero]; positivity
  rename_i m
  rw [coeff_succ,Real.norm_eq_abs,abs_div,abs_of_nonneg hn]
  rcases hn.eq_or_lt with he|hl
  · rw [← he,div_zero]; positivity
  apply (div_le_iff₀ hl).mpr
  refine (numerator_bound _ _ _ _).trans ?_
  have hi := (symmetric_bound R W p (hW p hp)).2
  have hk := (le_abs_self _).trans (show |length R W p| ≤ K by rw [← Real.norm_eq_abs]; exact hK p hp)
  linarith only [hi,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hn) hc]

end Curvature.Regional
