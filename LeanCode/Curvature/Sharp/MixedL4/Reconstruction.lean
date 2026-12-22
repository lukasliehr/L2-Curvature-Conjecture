import Curvature.Sharp.MixedL4.Band

/-!
# Recovering the supremum of the limit

A subsequence of the slab-independent L² reconstruction converges
almost everywhere. The extended sum controls all its partial sums
on a common set of full measure, even if the sum is infinite.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.MixedL4
open Sobolev (L2Class axis)

variable {E : Type*} [NormedAddCommGroup E] {v : L2Class 2 E}

theorem sup_sum {f : ℕ → L2Class 2 E} (hs : HasSum f v) :
    eLpNorm v ⊤ volume ≤ ∑' j, eLpNorm (f j) ⊤ volume := by
  obtain ⟨k,_,ht⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hs.tendsto_sum_nat).exists_seq_tendsto_ae
  have he (n : ℕ) := Lp.coeFn_finsetSum (Finset.range (k n)) f
  have hb (j : ℕ) : ∀ᵐ x ∂volume, ‖f j x‖ₑ ≤ eLpNorm (f j) ⊤ volume := ae_le_eLpNormEssSup
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ht,ae_all_iff.mpr he,ae_all_iff.mpr hb] with x hx hxe hxb
  refine le_of_tendsto hx.enorm (.of_forall fun n => ?_)
  rw [hxe n,Finset.sum_apply]
  exact (enorm_sum_le_of_le _ (fun j _ => hxb j)).trans (ENNReal.sum_le_tsum _)

theorem split_sum {f : ℕ → L2Class 2 E} (hs : HasSum f v) {a : ℕ → ℝ≥0∞}
    (h₀ : eLpNorm (f 0) ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * ‖v‖ₑ)
    (h : ∀ j, 0 < j → eLpNorm (f j) ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * a j) :
    eLpNorm v ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) *
      (‖v‖ₑ + ∑' j : ℕ, a (j+1)) := by
  refine (sup_sum hs).trans ?_
  rw [tsum_eq_zero_add' ENNReal.summable,mul_add,← ENNReal.tsum_mul_left]
  exact add_le_add h₀ (ENNReal.tsum_le_tsum fun j => h _ (Nat.succ_pos j))

theorem sum_partials (a : Fin 2 → ℕ → ℝ≥0∞) :
    (∑' j : ℕ, ∑ i, a i (j+1)) ≤ ∑ i, ∑' j, a i j := by
  simp only [Fin.sum_univ_two,ENNReal.tsum_add]
  exact add_le_add (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (a 0))
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (a 1))

variable (C : Cutoff)
section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem low (v : L2Class 2 E) :
    eLpNorm (project C 0 v) ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * ‖v‖ₑ := by
  refine (project_localized C 0 v).infty.trans ?_
  rw [scale,pow_zero,mul_one,ENNReal.ofReal_mul (kernelConstant_pos 1).le,ofReal_norm]
  exact mul_le_mul_right (enorm_le_iff_norm_le.mpr (norm_project_le C 0 v)) _

theorem partials (v : L2Class 2 E) :
    eLpNorm v ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * (‖v‖ₑ +
      ∑ i, ∑' j, eLpNorm (fun x => fderiv ℝ (rep (project C j v)) x (axis i)) 2 volume) := by
  let a := fun i j => eLpNorm (fun x => fderiv ℝ (rep (project C j v)) x (axis i)) 2 volume
  refine (split_sum (project_hasSum C v) (a := fun j => ∑ i, a i j) (low C v)
    (fun j hj => band_partials (project_localized C j v) hj)).trans ?_
  exact mul_le_mul_right (add_le_add_right (sum_partials a) _) _

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_low (v : L2Class 2 E) :
    eLpNorm (realProject C 0 v) ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * ‖v‖ₑ := by
  refine (realProject_localized C 0 v).infty.trans ?_
  rw [scale,pow_zero,mul_one,ENNReal.ofReal_mul (kernelConstant_pos 1).le,ofReal_norm]
  exact mul_le_mul_right (enorm_le_iff_norm_le.mpr (norm_realProject_le C 0 v)) _

theorem real_partials (v : L2Class 2 E) :
    eLpNorm v ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * (‖v‖ₑ +
      ∑ i, ∑' j, eLpNorm (fun x => fderiv ℝ (realRep (realProject C j v)) x (axis i)) 2 volume) := by
  let a := fun i j => eLpNorm (fun x => fderiv ℝ (realRep (realProject C j v)) x (axis i)) 2 volume
  refine (split_sum (realProject_hasSum C v) (a := fun j => ∑ i, a i j) (real_low C v)
    (fun j hj => real_band_partials (realProject_localized C j v) hj)).trans ?_
  exact mul_le_mul_right (add_le_add_right (sum_partials a) _) _

end Real

theorem constant_sup {T : ℝ} (hT : 0 < T) (f : X → E) :
    eLpNorm (fun z : ℝ × X => f z.2) ⊤ (slab T) = eLpNorm f ⊤ volume := by
  haveI : NeZero (time T) := ⟨fun h => by
    have hh := time_mass T
    rw [h,Measure.coe_zero,Pi.zero_apply] at hh
    exact (ENNReal.ofReal_pos.mpr hT).ne hh⟩
  apply le_antisymm
  · exact eLpNormEssSup_le_of_ae_enorm_bound
      ((Measure.quasiMeasurePreserving_snd (μ := time T)).ae ae_le_eLpNormEssSup)
  · have h : ∀ᵐ z ∂slab T, ‖f z.2‖ₑ ≤ eLpNorm (fun z : ℝ × X => f z.2) ⊤ (slab T) :=
      ae_le_eLpNormEssSup
    obtain ⟨_,hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
    exact eLpNormEssSup_le_of_ae_enorm_bound hx

end Curvature.Sharp.MixedL4
