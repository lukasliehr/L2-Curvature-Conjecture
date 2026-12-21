import Curvature.Measure.LengthTriangle
import Curvature.Measure.ExtendedHolder

/-!
# Nonnegative series in the extended Lᵖ seminorm

Lemma 22.6 (`st:fm024-4:nonnegative-sums`). Pointwise values and
the upper bound may be infinite. At infinity use a single conull
set for all partial sums.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Heat
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {p : ℝ≥0∞}
    {f : ℕ → Y → ℝ≥0∞}

theorem sup_norm (hp : 1 ≤ p) (hf : ∀ i, Measurable (f i)) (hm : Monotone f) :
    eLpNorm (fun x => ⨆ n, f n x) p μ = ⨆ n, eLpNorm (f n) p μ := by
  by_cases he : p = ∞
  · simp only [he,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,enorm_eq_self]
    refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup_le fun n => ?_)
    · filter_upwards [ae_all_iff.mpr (fun n => ENNReal.ae_le_essSup (μ := μ) (f n))] with x hx
      exact iSup_le fun n => (hx n).trans (le_iSup (fun i => essSup (f i) μ) n)
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [ENNReal.ae_le_essSup (μ := μ) (fun x => ⨆ n, f n x)] with x hx
      exact (le_iSup (fun i => f i x) n).trans hx
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have ht := ENNReal.toReal_pos hp₀ he
  have hu (x : Y) : (⨆ n, f n x) ^ p.toReal = ⨆ n, (f n x) ^ p.toReal :=
    (ENNReal.orderIsoRpow p.toReal ht).map_iSup _
  have hs : Monotone (fun n => fun x => f n x ^ p.toReal) :=
    fun i j h x => ENNReal.rpow_le_rpow (hm h x) ht.le
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ he,enorm_eq_self,hu]
  rw [lintegral_iSup (fun n => (hf n).pow_const _) hs]
  exact (ENNReal.orderIsoRpow (1/p.toReal) (one_div_pos.mpr ht)).map_iSup _

theorem nonnegative_sums (μ : Measure Y) (hp : 1 ≤ p) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑' i, f i x) ∧
      eLpNorm (fun x => ∑' i, f i x) p μ ≤ ∑' i, eLpNorm (f i) p μ := by
  let g := fun n => ∑ i ∈ Finset.range n, f i
  have he : (fun x => ∑' i, f i x) = fun x => ⨆ n, g n x := by
    funext x
    simp only [ENNReal.tsum_eq_iSup_nat,g,Finset.sum_apply]
  have hg (n : ℕ) : Measurable (g n) := by
    have he' : g n = (fun x => ∑ i ∈ Finset.range n, f i x) := funext fun x => Finset.sum_apply ..
    rw [he']
    exact Finset.measurable_sum _ fun i _ => hf i
  have hm : Monotone g := by
    intro i j h x
    simp only [g,Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => zero_le
  rw [he,sup_norm hp hg hm]
  exact ⟨Measurable.iSup hg,iSup_le fun n =>
    (eLpNorm_sum_le (s := Finset.range n) (fun i _ => (hf i).aestronglyMeasurable) hp).trans
      (ENNReal.sum_le_tsum _)⟩

end Curvature.Heat
