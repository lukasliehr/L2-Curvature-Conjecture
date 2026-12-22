import Curvature.Einstein.BottomConstraints.Basic
import Curvature.Registration.Scalar.Flow.Basic

/-!
# Smooth data from within the normal slab

For `st:fd029-7:bottom-constraints` the zeroth and first time jets
produce a smooth spatial pair. The within-derivative is the one-sided
time derivative at zero, even when the fields off the slab are arbitrary.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.BottomConstraints

open Sobolev (axis)
open CanonicalData (sliceIn)
open Registration.Scalar (smooth_of_germs)

variable {s : ℝ} {U : Set SpatialVector} {n : X → ℝ} {g : X → Sym 3} {D : Set X} {z : X}

theorem coefficients_smooth (hn : ContDiffOn ℝ ∞ n D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (coefficients n g) D := by
  apply symmetric_smooth
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hn.pow 2).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact symmetric_entry hg _ _

theorem coefficients_regular (hn : 0 < n z) (hg : (g z).val.PosDef) :
    coefficients n g z ∈ regular := by
  refine IsUnit.of_mul_eq_one (block (-(n z)^2)⁻¹ 0 0 (g z).val⁻¹) ?_
  change block (-(n z)^2) 0 0 (g z).val * _ = _
  rw [block_mul,(g z).val.mul_nonsing_inv ((g z).val.isUnit_iff_isUnit_det.mp hg.isUnit)]
  rw [mul_inv_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hn.ne'))]
  simp

theorem ambient_metric (ho : IsOpen D) (hn : ContDiffOn ℝ ∞ n D) (hg : ContDiffOn ℝ ∞ g D)
    (hp : ∀ z ∈ D, 0 < n z) (hd : ∀ z ∈ D, (g z).val.PosDef) :
    Chart.IsMetricOn (ambient n g) D :=
  Einstein.isMetricOn ho (coefficients_smooth hn hg)
    (fun z hz => coefficients_regular (hp z hz) (hd z hz))

namespace Data

variable (d : Data s U n g)
include d

theorem lapse_smooth : ContDiffOn ℝ ∞ n (domain s U) := smooth_of_germs d.lapse

theorem spatial_smooth : ContDiffOn ℝ ∞ g (domain s U) := smooth_of_germs d.spatial

theorem normal_smooth : ContDiffOn ℝ ∞ (normal n) (domain s U) :=
  (d.lapse_smooth.inv fun z hz => (d.positive z hz).ne').smul contDiffOn_const

theorem metric_inside : Chart.IsMetricOn (ambient n g) (inside s U) :=
  ambient_metric (inside_open _ d.openSet) (d.lapse_smooth.mono inside_subset)
    (d.spatial_smooth.mono inside_subset) (fun z hz => d.positive z (inside_subset hz))
    (fun z hz => d.definite z (inside_subset hz))

theorem time_jet {x : SpatialVector} (hx : x ∈ U) :
    HasDerivWithinAt (fun t => g (point t x))
      (fderivWithin ℝ g (domain s U) (point 0 x) (axis 0)) (Icc 0 s) 0 := by
  have hl : HasDerivAt (fun t => point t x) (axis 0) 0 := by
    have he : (fun t => point t x) = fun t => point 0 x + t • (axis 0 : X) := by
      funext t
      ext i
      cases i using Fin.cases <;> simp [axis]
    rw [he]
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (axis 0 : X)).const_add (point 0 x))
  have hd := (d.spatial_smooth.differentiableOn (by simp) _ (d.bottom hx)).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt _ hl.hasDerivWithinAt fun _ ht => mem_domain.mpr ⟨ht,hx⟩

theorem second_entry (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => second (domain s U) n g z i j) (domain s U) := by
  have hm := (d.spatial_smooth.fderivWithin d.unique (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := axis 0))
  have hi := ((contDiffOn_const (c := (2:ℝ))).mul d.lapse_smooth).inv
    (fun z hz => (mul_pos (by norm_num) (d.positive z hz)).ne')
  exact hi.neg.mul (symmetric_entry hm i j)

theorem patch : ConstraintFields.Patch U (induced g) (initial (domain s U) n g) :=
  ⟨d.openSet,fun i j => (symmetric_entry d.spatial_smooth i j).comp sliceIn.contDiff.contDiffOn
    d.bottom,fun i j => (d.second_entry i j).comp sliceIn.contDiff.contDiffOn d.bottom,
    fun _ hx => d.definite _ (d.bottom hx),fun _ _ => (symm _).smul _⟩

end Data
end Curvature.Einstein.BottomConstraints
