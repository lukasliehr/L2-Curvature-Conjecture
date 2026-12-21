import Curvature.Analysis.PositiveMatrix
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Sobolev.SchwartzCoordinates
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# A uniformly comparable Riemannian plane in its global chart

Definition 22.10(1) (`st:heat-a:plane`). Put the given global chart to use
from the outset. The coordinate metric is an actual bilinear field on the
Euclidean model, with the Levi-Civita connection of that field. No bound
on a derivative of the metric is part of the comparison constant.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Manifold ContDiff Matrix Real
noncomputable section

namespace Curvature.Heat.Plane

open Sobolev (axis sum_coord_axis)

abbrev X := Sobolev.Domain 2
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- After identifying the surface with its given global coordinates. -/
structure Comparable (c : ℝ) where
  one_le : 1 ≤ c
  g : X → Chart.Form X
  smooth : ContDiff ℝ ∞ g
  symm : ∀ x v w, g x v w = g x w v
  bounds : ∀ x v, c⁻¹ * ‖v‖ ^ 2 ≤ g x v v ∧ g x v v ≤ c * ‖v‖ ^ 2

namespace Comparable

variable {c : ℝ} (P : Comparable c)
local notation "I" => 𝓘(ℝ, X)

include P in
theorem pos : 0 < c := zero_lt_one.trans_le P.one_le

theorem positive (x v : X) (hv : v ≠ 0) : 0 < P.g x v v :=
  (mul_pos (inv_pos.mpr P.pos) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (P.bounds x v).1

theorem injective (x : X) : Function.Injective (P.g x) := by
  intro u v huv
  by_contra hne
  have hz : P.g x (u - v) = 0 := by rw [map_sub, huv, sub_self]
  exact (P.positive x _ (sub_ne_zero.mpr hne)).ne' (DFunLike.congr_fun hz (u - v))

theorem chart : Chart.IsMetricOn P.g univ :=
  ⟨isOpen_univ,P.smooth.contDiffOn,fun x _ => P.symm x,fun x _ =>
    Chart.Form.invertible_of_injective (P.injective x)⟩

def field : BilinearField I X := fun x => P.g x

theorem riemannian : IsRiemannian I P.field := by
  refine ⟨smoothMetric_iff_entries.mpr
    ⟨fun x => P.symm x,P.injective,?_⟩,fun x => P.positive x⟩
  rw [Atlas.smoothEntries_iff_preferred]
  intro a
  refine P.smooth.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt X a).open_target.mem_nhds ((chartAt X a).map_source
    (mem_chart_source X a))] with x hx
  rw [← chartMetric_eq_coefficients P.field a hx]
  have he (p : X) : chartD I a p = ContinuousLinearMap.id ℝ X := by
    rw [chartD, extChartAt_model_space_eq_id]
    exact mfderiv_id
  ext v w
  rw [chartMetric_apply]
  simp only [he]
  change P.g x ((ContinuousLinearMap.id ℝ X).inverse v)
    ((ContinuousLinearMap.id ℝ X).inverse w) = _
  rw [ContinuousLinearMap.inverse_id]
  rfl

def matrix (x : X) : Mat := Matrix.of fun i j => P.g x (axis i) (axis j)

theorem matrix_smooth (i j : Fin 2) : ContDiff ℝ ∞ fun x => P.matrix x i j :=
  (P.smooth.clm_apply contDiff_const).clm_apply contDiff_const

theorem matrix_symm (x : X) : (P.matrix x).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => P.symm x _ _

theorem quadratic (x v : X) : v.ofLp ⬝ᵥ P.matrix x *ᵥ v.ofLp = P.g x v v := by
  calc
    _ = P.g x (∑ i, v i • axis i) (∑ j, v j • axis j) := by
      simp only [matrix,Matrix.of_apply,dotProduct,Matrix.mulVec,map_sum,map_smul,
        _root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_coord_axis]

theorem det_and_inverse (x : X) :
    (c⁻¹ ^ 2 ≤ (P.matrix x).det ∧ (P.matrix x).det ≤ c ^ 2) ∧
    ∀ v : X, c⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (P.matrix x)⁻¹ *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ (P.matrix x)⁻¹ *ᵥ v.ofLp ≤ c * ‖v‖ ^ 2 := by
  have hc : c⁻¹ ≤ c := (inv_le_one_of_one_le₀ P.one_le).trans P.one_le
  simpa only [inv_inv] using (positive_matrix_bounds (P.matrix_symm x)
    (inv_pos.mpr P.pos) hc (fun v => by rw [P.quadratic]; exact P.bounds x v)).2

theorem det_pos (x : X) : 0 < (P.matrix x).det :=
  (pow_pos (inv_pos.mpr P.pos) 2).trans_le (P.det_and_inverse x).1.1

def ρ (x : X) := √(P.matrix x).det

theorem density (x : X) : c⁻¹ ≤ P.ρ x ∧ P.ρ x ≤ c :=
  ⟨(Real.sqrt_sq (inv_pos.mpr P.pos).le).symm.trans_le
      (Real.sqrt_le_sqrt (P.det_and_inverse x).1.1),
    (Real.sqrt_le_sqrt (P.det_and_inverse x).1.2).trans_eq (Real.sqrt_sq P.pos.le)⟩

theorem density_pos (x : X) : 0 < P.ρ x := (inv_pos.mpr P.pos).trans_le (P.density x).1

theorem density_sq (x : X) : P.ρ x ^ 2 = (P.matrix x).det := Real.sq_sqrt (P.det_pos x).le

theorem density_smooth : ContDiff ℝ ∞ P.ρ := by
  refine ContDiff.sqrt ?_ (fun x => (P.det_pos x).ne')
  simp only [Matrix.det_fin_two]
  exact ((P.matrix_smooth 0 0).mul (P.matrix_smooth 1 1)).sub
    ((P.matrix_smooth 0 1).mul (P.matrix_smooth 1 0))

/-- The measure is on the Borel sets of the global chart. -/
def μ : Measure X := volume.withDensity fun x => ENNReal.ofReal (P.ρ x)

instance : IsLocallyFiniteMeasure P.μ :=
  IsLocallyFiniteMeasure.withDensity_ofReal P.density_smooth.continuous

theorem volume_ac : volume ≪ P.μ :=
  withDensity_absolutelyContinuous' P.density_smooth.continuous.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun x => (ENNReal.ofReal_pos.mpr (P.density_pos x)).ne')

instance : P.μ.IsOpenPosMeasure := P.volume_ac.isOpenPosMeasure

theorem ae_iff {p : X → Prop} : (∀ᵐ x ∂P.μ, p x) ↔ ∀ᵐ x ∂volume, p x :=
  ⟨fun h => P.volume_ac.ae_le h,fun h => (withDensity_absolutelyContinuous _ _).ae_le h⟩

/-- The output index of the Christoffel symbols is first. -/
def Γ (k i j : Fin 2) (x : X) : ℝ := Chart.christoffel P.g x (axis i) (axis j) k

theorem Γ_smooth (k i j : Fin 2) : ContDiff ℝ ∞ (P.Γ k i j) :=
  (EuclideanSpace.proj k : X →L[ℝ] ℝ).contDiff.comp
    (((contDiffOn_univ.mp P.chart.smooth_christoffel).clm_apply contDiff_const).clm_apply
      contDiff_const)

theorem Γ_symm (k i j : Fin 2) (x : X) : P.Γ k i j x = P.Γ k j i x := by
  rw [Γ,Γ,P.chart.christoffel_symm (mem_univ x)]

end Comparable
end Curvature.Heat.Plane
