import Curvature.Registration.Family.Member.Scaling
import Curvature.Registration.Family
import Curvature.Calculus.Overlap

/-!
# Summing registered curvature inequalities over the terminal cover

Lemma 125.18 (`st:fd188-2:window`). Work first with an arbitrary
nonnegative family of fluxes. Retain the joint inequality through
summation, using the terminal cover and transported multiplicity on
the actual original leaves. The positive scaling factor cancels only
from the physical energy estimate.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Registered
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {W : StripWindow K v₀} {F : FamilyConstants} {A : SignedReference s cStar Cext M η}
    {ι : Type*} (P : Registered W F A ι) (f : ι → ℝ≥0∞)
    (h : ∀ i, (1/2 : ℝ≥0∞) * f i ^ 2 +
      (∫⁻ p in (P.I i).G.inner, W.leafSq W.b 0 p ∂W.leafVolume W.b) ≤
      ENNReal.ofReal F.CE * ENNReal.ofReal W.r *
        ∫⁻ p in (P.I i).G.U, W.ambientSq W.a p ∂W.dev.volume W.a)

theorem covered_integral :
    ENNReal.ofReal W.r * W.dev.curvatureSize W.b ^ 2 ≤
      ∑' i, ∫⁻ p in (P.I i).G.inner, W.leafSq W.b 0 p ∂W.leafVolume W.b := by
  letI := P.index
  have he := W.scaled_integral W.b univ
  rw [Measure.restrict_univ,Measure.restrict_univ,W.ambientSq_integral] at he
  exact he.symm.trans_le (lintegral_cover _ (W.leafSq_measurable W.b 0)
    (fun i => (P.I i).open_inner.measurableSet) P.overlap.covers)

theorem transported_sum :
    (∑' i, ∫⁻ p in (P.I i).G.U, W.ambientSq W.a p ∂W.dev.volume W.a) ≤
      F.N * W.dev.curvatureSize W.a ^ 2 := by
  letI := P.index
  rw [← W.ambientSq_integral]
  exact lintegral_overlap_ncard _ (W.ambientSq_measurable W.a)
    (fun i => (P.I i).open_U.measurableSet) P.overlap.transported

include h in
theorem combined_of_member :
    (1/2 : ℝ≥0∞) * (∑' i, f i ^ 2) + ENNReal.ofReal W.r * W.dev.curvatureSize W.b ^ 2 ≤
      ENNReal.ofReal F.CE * F.N * ENNReal.ofReal W.r * W.dev.curvatureSize W.a ^ 2 := by
  have hu := ENNReal.tsum_le_tsum h
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left] at hu
  refine (add_le_add le_rfl P.covered_integral).trans (hu.trans ?_)
  exact (mul_le_mul_right P.transported_sum _).trans_eq (by ring)

include h in
theorem sums_of_member :
    (∑' i, f i ^ 2) ≤ 2 * ENNReal.ofReal F.CE * F.N *
      ENNReal.ofReal W.r * W.dev.curvatureSize W.a ^ 2 ∧
    W.dev.curvatureSize W.b ^ 2 ≤ ENNReal.ofReal F.CE * F.N * W.dev.curvatureSize W.a ^ 2 := by
  have hu := P.combined_of_member f h
  constructor
  · have H := mul_le_mul_right (le_self_add.trans hu) (2:ℝ≥0∞)
    rw [one_div,← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul] at H
    exact H.trans_eq (by ring)
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr W.scale).ne'
      ENNReal.ofReal_ne_top).mp
    exact (le_add_self.trans hu).trans_eq (by ring)

include h in
theorem flux_finite_of_member : (∑' i, f i ^ 2) < ⊤ := by
  have ha := (W.window.curvature.bound W.a W.left).1.trans_lt ENNReal.ofReal_lt_top
  refine (P.sums_of_member f h).1.trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      (ENNReal.natCast_lt_top _)) ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ha)

end Curvature.Registration.Family.Registered
