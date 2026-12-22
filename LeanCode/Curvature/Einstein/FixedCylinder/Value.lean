import Curvature.Einstein.FixedCylinder.Mixed

/-!
# Order zero on the fixed time interval

Bound the increment between zero and either time cap by the velocity
bound on the segment. This includes zero amplitude and does not
require decay of the spacetime metric itself.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.FixedCylinder

open CanonicalSlab (initialMetric initialVelocity)
open Iteration (Domain size pathSize openSlab metricField timeJet Uniform)
open Reduction (State E)

variable {Λ a T B₂ R τ : ℝ} {D B : ℕ → ℝ} {h k : ConstraintFields.Field}
    {C : ℕ → ℕ → ℝ} {G : Iteration.Field E} {U : Iteration.Field State}

theorem velocity (hs : Uniform Λ T R C (initialMetric h) (initialVelocity h k) G U)
    {t : ℝ} (ht : |t| < T) (x : Domain) :
    HasDerivAt (fun s => G s x) (Reduction.row 0 (U t x)) t := by
  have hm := Iteration.point_mem_openSlab (abs_lt.mp ht) x
  have hd := (hs.solves.smooth.contDiffAt
    ((Iteration.isOpen_openSlab _).mem_nhds hm)).differentiableAt (by simp)
  have he := congrFun (hs.state _ hm) 0
  rw [Iteration.inSpacetime_point] at he
  have eq : fderiv ℝ (entryEquiv 4 ∘ metricField G) (point t x) (Sobolev.axis 0) =
      Reduction.row 0 (U t x) := by
    rw [((entryEquiv 4).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
    apply Reduction.decode.injective
    exact ((entryEquiv 4).symm_apply_apply _).trans he
  have hv := EndWaves.Transfer.slice_time ((entryEquiv 4).differentiableAt.comp _ hd)
  rw [eq] at hv
  simpa only [Function.comp_apply,Iteration.metricField_point,Reduction.decode,
    ContinuousLinearEquiv.apply_symm_apply] using hv

theorem value (hs : Uniform Λ T R C (initialMetric h) (initialVelocity h k) G U)
    (ht : τ ∈ Ioo (0:ℝ) T)
    (hb : ∀ j m : ℕ, pathSize (Icc (-τ) τ) m (timeJet τ j U) ≤ Filled.rates D C B₂ B j m * a)
    {A : ℝ} (x : Domain) (hx : ‖initialMetric h x - entryEquiv 4 eta‖ ≤ A * a)
    (t : ℝ) (ht' : |t| ≤ τ) :
    ‖G t x - entryEquiv 4 eta‖ ≤
      (A + τ * Weighted.C₂.toReal * Filled.rates D C B₂ B 0 2) * a := by
  have hz : (0:ℝ) ∈ Icc (-τ) τ := ⟨neg_nonpos.mpr ht.1.le,ht.1.le⟩
  have hi : G 0 x = initialMetric h x := by
    have H := (hs.data x (Iteration.point_mem_openSlab
      (abs_lt.mp ((abs_le.mpr hz).trans_lt ht.2)) x)).1
    rw [Iteration.metricField_point,Function.comp_apply] at H
    exact Reduction.decode.injective H
  have hu := hs.smooth _ ht
  have h₂ := hb 0 2
  rw [show timeJet τ 0 U = U by funext s y; simp [timeJet]] at h₂
  let L := Weighted.C₂.toReal * (Filled.rates D C B₂ B 0 2 * a)
  have hd (s) (h : s ∈ Icc (-τ) τ) :
      HasDerivWithinAt (fun r => G r x) (Reduction.row 0 (U s x)) (Icc (-τ) τ) s :=
    (velocity hs ((abs_le.mpr h).trans_lt ht.2) x).hasDerivWithinAt
  have hh (s) (h : s ∈ Icc (-τ) τ) : ‖Reduction.row 0 (U s x)‖ ≤ L :=
    (Reduction.row_le 0 _).trans ((pointwise hu h x).trans
      (mul_le_mul_of_nonneg_left ((hu.size_le_pathSize isCompact_Icc 2 h).trans h₂)
        ENNReal.toReal_nonneg))
  have hl := (norm_nonneg _).trans (hh 0 hz)
  have he := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hh hz
    (abs_le.mp ht')
  rw [sub_zero,Real.norm_eq_abs,hi] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (initialMetric h x) _).trans
    ((add_le_add (he.trans (mul_le_mul_of_nonneg_left ht' hl)) hx).trans_eq ?_)
  unfold L
  ring

end Curvature.Einstein.FixedCylinder
