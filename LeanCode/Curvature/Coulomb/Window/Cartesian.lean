import Curvature.Coulomb.Setting
import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Measure.CoordinateDensity.Differential

/-!
# Fields on `ℝ³` in the global chart

Entries, coefficients, volume and pairings of `st:coulomb-restart:setting` when the slice is
`ℝ³` with its identity chart. They are used in `st:fm043-1:coordinate-divergence` and for the
leaves of a window.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Atlas (coefficients constantField)
open CoordinateDensity (matrix density form)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {g : BilinearField I X}

theorem refl_chart : ξ ∈ maximalAtlas I ∞ X := chart_mem_maximalAtlas (0 : X)

theorem axes_axis (k : Fin 3) : axes k = axis k := by
  rw [axes,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rfl

theorem constantField_refl (v y : X) : constantField ξ v y = v := by
  change (mfderiv I I (id : X → X) y).inverse v = v
  rw [mfderiv_id]
  change (ContinuousLinearMap.id ℝ X).inverse v = v
  rw [ContinuousLinearMap.inverse_id]
  rfl

/-- The entries in the identity chart are the values on the axes. -/
theorem entry_refl (U : Field X V i) (J : Fin i → Fin 3) (y : X) :
    entry ξ U J y = U y fun j => (axis (J j) : X) := by
  change U y (fun j => constantField ξ (axes (J j)) y) = _
  simp only [constantField_refl,axes_axis]

theorem coefficients_refl (g : BilinearField I X) : coefficients ξ g = form g :=
  Temporal.Interior.coefficients_refl (form g)

theorem gram_refl (g : BilinearField I X) (y : X) :
    Chart.gram (coefficients ξ g y) axes = matrix g y := by
  rw [coefficients_refl]
  rfl

/-- The differential in the identity chart. -/
theorem entry_differential {v : X → V} (J : Fin 1 → Fin 3) (y : X) :
    entry ξ (differential v) J y = fderiv ℝ v y (axis (J 0)) := by
  rw [entry_refl,differential_apply,mvfderiv,mfderiv_eq_fderiv]
  rfl

variable (hg : IsRiemannian I g)
include hg

theorem density_positive (y : X) : 0 < density g y := by
  rw [CoordinateDensity.density_eq hg]
  exact metricDensity_pos _ ((CoordinateDensity.metric_on hg).invertible y (mem_univ y))

/-- The metric volume has the density `√(det g)`. -/
theorem volume_density : volumeMeasure hg =
    volume.withDensity fun y => ENNReal.ofReal (density g y) := CoordinateDensity.volume_eq hg

theorem integral_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : X → E) :
    ∫ y, u y ∂volumeMeasure hg = ∫ y, density g y • u y := by
  have hm : Measurable fun y => (density g y).toNNReal :=
    (CoordinateDensity.density_smooth hg).continuous.measurable.real_toNNReal
  rw [volume_density hg,show (fun y => ENNReal.ofReal (density g y)) =
    fun y => ((density g y).toNNReal : ℝ≥0∞) from rfl,integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact congrArg (· • u y) (Real.coe_toNNReal _ (density_positive hg y).le)

theorem ae_density {P : X → Prop} : (∀ᵐ y ∂volumeMeasure hg, P y) ↔ ∀ᵐ y, P y := by
  have hm : Measurable fun y => ENNReal.ofReal (density g y) :=
    (CoordinateDensity.density_smooth hg).continuous.measurable.ennreal_ofReal
  rw [volume_density hg,ae_withDensity_iff hm]
  exact eventually_congr (.of_forall fun y =>
    ⟨fun h => h (ENNReal.ofReal_pos.mpr (density_positive hg y)).ne',fun h _ => h⟩)

/-- Pairing of two one-forms by the inverse matrix. -/
theorem pair_refl (F W : Field X V 1) (y : X) : pair hg F W y =
    ∑ a, ∑ b, (matrix g y)⁻¹ a b * ⟪entry ξ F (fun _ => a) y,entry ξ W (fun _ => b) y⟫ := by
  have h := pair_entries hg refl_chart F W (mem_univ y : y ∈ (ξ).target)
  rw [show (ξ).symm y = y from rfl,gram_refl] at h
  rw [h,← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_one]
  rfl

/-- The trace of a field of rank two by the inverse matrix. -/
theorem traceForm_refl (G : Field X V 2) (y : X) :
    traceForm hg G y = ∑ a, ∑ b, (matrix g y)⁻¹ a b • entry ξ G ![a,b] y := by
  let b : Basis (Fin 3) ℝ (TangentSpace I y) := axes
  rw [traceForm,Sequence.Bundle.trace_contract hg b]
  have hG : LinearMap.BilinForm.toMatrix b (g y).toBilinForm = matrix g y := rfl
  rw [hG,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply,entry_refl]
  refine congrArg (_ • ·) (congrArg (G y) (funext fun l => ?_))
  fin_cases l
  · exact axes_axis j
  · exact axes_axis k

end Curvature.Coulomb
