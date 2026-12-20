import Curvature.Extension.Classical.Interior.Basic
import Curvature.Extension.Classical.Products.Scalar
import Curvature.Sobolev.Morrey

/-!
# L⁶ control of a correction on its agreement set

The two components have different weighted orders. In each component
the one-derivative Sobolev inequality controls an L⁶ field with a
nonnegative weight exponent. Restriction then gives the same estimate
on any subset of the agreement set.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Interior.Holder

open Weighted

def componentConstant (s : ℕ) (δ : ℝ) :=
  (sixConstant δ).toReal * backConstant s δ

theorem componentConstant_nonneg (s : ℕ) (δ : ℝ) : 0 ≤ componentConstant s δ := by
  unfold componentConstant
  positivity

theorem component_six {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {s : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ firstWeight δ)
    (u : Ordered V s δ) :
    eLpNorm u.repr 6 volume ≤ ENNReal.ofReal (componentConstant s δ * ‖u‖) := by
  have hm := mem_iff.mp u.mem
  have ht := hm.of_le hs
  have he : eLpNorm u.repr 6 volume ≤ sixConstant δ * weightedNorm ⊤ s δ u.repr := by
    refine le_trans ?_ (ht.six.2.trans (ht.firstA_bound.trans
      (mul_le_mul_right (weightedNorm_mono_order hs _ _ _) _)))
    apply eLpNorm_mono
    intro x
    rw [powWeight, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos x).le _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (weight_ge_one x) hδ)
  apply he.trans
  rw [componentConstant, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (sixConstant_lt_top _).ne]
  refine mul_le_mul_right ?_ _
  exact (ENNReal.ofReal_toReal hm.2.ne).symm.le.trans (ENNReal.ofReal_le_ofReal u.original_bound)

def fieldConstant := componentConstant 2 (-1/2) + componentConstant 1 (-3/2)

theorem fieldConstant_nonneg : 0 ≤ fieldConstant :=
  add_nonneg (componentConstant_nonneg _ _) (componentConstant_nonneg _ _)

private theorem pair_norm_le (z : CorrectionValue) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [mul_nonneg (norm_nonneg z.fst) (norm_nonneg z.snd)]

set_option maxHeartbeats 650000 in
theorem represented_six {z : Correction} {w : X → CorrectionValue} (h : Represents z w) :
    eLpNorm w 6 volume ≤ ENNReal.ofReal (fieldConstant * ‖z‖) := by
  have h₁ := component_six (s := 2) (δ := -1/2) (by decide)
    (by norm_num [firstWeight]) z.val.fst
  have h₂ := component_six (s := 1) (δ := -3/2) le_rfl
    (by norm_num [firstWeight]) z.val.snd
  have hm : AEStronglyMeasurable z.val.fst.repr volume := by
    rw [← Weighted.vol_top]
    exact z.val.fst.mem.1.localL2.aestronglyMeasurable
  have hm' : AEStronglyMeasurable z.val.snd.repr volume := by
    rw [← Weighted.vol_top]
    exact z.val.snd.mem.1.localL2.aestronglyMeasurable
  have hle : eLpNorm w 6 volume ≤
      eLpNorm z.val.fst.repr 6 volume + eLpNorm z.val.snd.repr 6 volume := by
    have hh := eLpNorm_add_le hm.norm hm'.norm (by norm_num : 1 ≤ (6 : ℝ≥0∞))
    rw [eLpNorm_norm, eLpNorm_norm] at hh
    refine le_trans (eLpNorm_mono_ae ?_) hh
    filter_upwards [h.1,h.2] with x hx hx'
    rw [Pi.add_apply, hx, hx', Real.norm_of_nonneg (by positivity)]
    exact pair_norm_le _
  have ha := componentConstant_nonneg 2 (-1/2)
  have hb := componentConstant_nonneg 1 (-3/2)
  apply hle.trans
  rw [fieldConstant, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add
    (h₁.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ z.val) ha)))
    (h₂.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ z.val) hb)))

theorem local_six {v : X → CorrectionValue} {H S : Set X} {B : ℝ}
    (h : Extends H v B) (hs : S ⊆ H) :
    eLpNorm v 6 (volume.restrict S) ≤ ENNReal.ofReal (fieldConstant * B) := by
  obtain ⟨z,hz,w,_,_,hr,he⟩ := h
  have hh : w =ᵐ[volume.restrict S] v := by
    obtain ⟨U,hu,hU,h'⟩ := mem_nhdsSet_iff_exists.mp he
    exact (ae_restrict_mem hu.measurableSet).mono
      (fun x hx ↦ h' hx) |>.filter_mono (ae_mono (Measure.restrict_mono_set _ (hs.trans hU)))
  rw [← eLpNorm_congr_ae hh]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((represented_six hr).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hz fieldConstant_nonneg)))

end Curvature.Extension.Classical.Interior.Holder
