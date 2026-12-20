import Curvature.Extension.Classical.Free.Metric
import Curvature.Extension.Classical.Entries
import Curvature.Geometry.EuclideanComparison

/-!
# From a Cartesian elliptic field to a complete Riemannian metric

Part (1) of `repair:classical-extension:theorem`. The construction
uses the actual symmetric matrix entries of the selected field. The
resulting length distance is the infimum over admissible piecewise C¹
paths, with comparison constants √(1/2) and √(3/2).
-/

open Filter MeasureTheory Set Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Final

/-- Turn a symmetric array into a continuous bilinear form. -/
def form (A : Sym) : Chart.Form X :=
  ∑ i : Spatial, ∑ j : Spatial, entries A.val i j •
    ((EuclideanSpace.proj i : X →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : X →L[ℝ] ℝ))

theorem form_apply (A : Sym) (v w : X) :
    form A v w = v.ofLp ⬝ᵥ (entries A.val).mulVec w.ofLp := by
  simp only [form, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_left_comm (entries A.val i j) (v i) (w j)

theorem form_symm (A : Sym) (v w : X) : form A v w = form A w v := by
  have hs := (mem_Sym _).mp A.property
  rw [form_apply, form_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [hs.apply i j]
    ring

/-- The same formula works on the tangent spaces of the model manifold. -/
def metricField (g : X → Sym) : BilinearField 𝓘(ℝ, X) X := fun x => form (g x)

theorem metricField_apply (g : X → Sym) (x v w : X) :
    metricField g x v w = v.ofLp ⬝ᵥ (matrixField g x).mulVec w.ofLp :=
  form_apply _ _ _

theorem metricField_chart (g : X → Sym) (a x v w : X) :
    chartMetric 𝓘(ℝ, X) (metricField g) a x v w = form (g x) v w := by
  have he (p : X) : chartD 𝓘(ℝ, X) a p = ContinuousLinearMap.id ℝ X := by
    rw [chartD, extChartAt_model_space_eq_id]
    exact mfderiv_id
  rw [chartMetric_apply]
  simp only [he]
  change form (g x) ((ContinuousLinearMap.id ℝ X).inverse v)
    ((ContinuousLinearMap.id ℝ X).inverse w) = _
  rw [ContinuousLinearMap.inverse_id]
  rfl

variable {g : X → Sym}

theorem form_smooth (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => form (g x)) := by
  unfold form
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact ((entry i j).contDiff.comp hg).smul contDiff_const

theorem metricField_symmetric (g : X → Sym) (x : X) (v w : TangentSpace 𝓘(ℝ, X) x) :
    metricField g x v w = metricField g x w v := form_symm (g x) v w

theorem metricField_entries (hg : ContDiff ℝ ∞ g) :
    Atlas.SmoothEntries (finBasis ℝ X) (metricField g) := by
  rw [Atlas.smoothEntries_iff_preferred]
  intro a
  refine (form_smooth hg).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt X a).open_target.mem_nhds ((chartAt X a).map_source
    (mem_chart_source X a))] with x hx
  rw [← chartMetric_eq_coefficients (metricField g) a hx]
  ext v w
  exact metricField_chart _ _ _ _ _

theorem metricField_positive (he : Elliptic g) (x v : X) (hv : v ≠ 0) :
    0 < metricField g x v v :=
  lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (sq_pos_of_pos (norm_pos_iff.mpr hv))) ((he x v).1.trans_eq (metricField_apply g x v v).symm)

theorem metricField_injective (he : Elliptic g) (x : X) :
    Function.Injective (metricField g x) := by
  intro u v huv
  by_contra hne
  have h := metricField_positive he x (u - v) (sub_ne_zero.mpr hne)
  have hz : metricField g x (u-v) = 0 := by rw [map_sub, huv, sub_self]
  exact h.ne' (DFunLike.congr_fun hz (u-v))

theorem riemannian (hg : ContDiff ℝ ∞ g) (he : Elliptic g) :
    IsRiemannian 𝓘(ℝ, X) (metricField g) :=
  ⟨smoothMetric_iff_entries.mpr
    ⟨metricField_symmetric g, metricField_injective he, metricField_entries hg⟩,
    fun x v => metricField_positive he x v⟩

theorem metric_complete (hg : ContDiff ℝ ∞ g) (he : Elliptic g) :
    let h := riemannian hg he
    (∀ x y : X, Real.sqrt (1/2) * ‖x-y‖ ≤ h.dist x y ∧
      h.dist x y ≤ Real.sqrt (3/2) * ‖x-y‖) ∧ h.SequentiallyComplete ∧
    @CompleteSpace X h.metric.toUniformSpace := by
  apply (riemannian hg he).metric_comparison (by norm_num) (by norm_num)
  intro x v
  rw [metricField_apply]
  exact he x v

/-- A direct existence statement retaining the witness of the metric in
the final distance and completeness assertions. -/
theorem complete_metric (hg : ContDiff ℝ ∞ g) (he : Elliptic g) :
    ∃ h : IsRiemannian 𝓘(ℝ, X) (metricField g),
      (∀ x y : X, Real.sqrt (1/2) * ‖x-y‖ ≤ h.dist x y ∧
        h.dist x y ≤ Real.sqrt (3/2) * ‖x-y‖) ∧
      h.SequentiallyComplete ∧ @CompleteSpace X h.metric.toUniformSpace :=
  ⟨riemannian hg he, metric_complete hg he⟩

end Curvature.Extension.Classical.Final
