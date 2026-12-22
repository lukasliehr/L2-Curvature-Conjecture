import Curvature.Optical.Cylinder.Metric

/-!
# Connection laws on the null cylinder

Derive the scalar Leibniz rule and the moving-input formula for
spatial one-forms, using differentiation within the closed slab.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Transported

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)
    {z : Base} {F G : A.Section}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

def spatialMap (p : M) : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  LinearMap.id + ((g p).toBilinForm.flip (A.T p)).smulRight (A.T p)

theorem spatialMap_apply (p : M) (Y : TangentSpace I p) :
    A.spatialMap p Y = A.project p Y := rfl

theorem spatialMap_fix (p : M) (Y : TangentSpace I p) (h : g p (A.T p) Y = 0) :
    A.spatialMap p Y = Y := by
  rw [A.spatialMap_apply,project,A.metric.symm p Y,h,zero_smul,add_zero]

def readSpatial (z : Base) : E →ₗ[ℝ] TangentSpace I (A.Φ z) :=
  (A.spatialMap (A.Φ z)).comp (chartD I (A.Φ z) (A.Φ z)).inverse.toLinearMap

theorem readSpatial_components (hF : A.IsSpatial F) (hz : z ∈ D) :
    A.readSpatial z (A.components (A.Φ z) F z) = F z := by
  rw [readSpatial,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,components,
    (chartD_invertible I (mem_extChartAt_source _)).inverse_apply_self,A.spatialMap_fix _ _ (hF z hz)]

theorem readSpatial_ambient (F : A.Section) (hz : z ∈ D) (X : Base) :
    A.readSpatial z (A.ambient F z X) = A.nablaE F z X := (A.nablaE_eq hz F X).symm

theorem nablaE_linear (hz : z ∈ D) (Y : A.Section) (X V : Base) (c : ℝ) :
    A.nablaE Y z (c • X + V) = c • A.nablaE Y z X + A.nablaE Y z V := by
  simp only [← A.readSpatial_ambient _ hz]
  have he : A.ambient Y z (c • X + V) = c • A.ambient Y z X + A.ambient Y z V := by
    simp only [ambient,Along.cov,Along.tangent,map_add,map_smul,add_apply,smul_apply,smul_add]
    abel
  rw [he,map_add,map_smul]

theorem nablaE_add (hz : z ∈ D)
    (hf : DifferentiableWithinAt ℝ (A.components (A.Φ z) F) D z)
    (hg : DifferentiableWithinAt ℝ (A.components (A.Φ z) G) D z) (X : Base) :
    A.nablaE (fun y => F y + G y) z X = A.nablaE F z X + A.nablaE G z X := by
  have he : A.components (A.Φ z) (fun y => F y + G y) =
      A.components (A.Φ z) F + A.components (A.Φ z) G := funext fun _ => map_add _ _ _
  simp only [← A.readSpatial_ambient _ hz,← map_add]
  apply congrArg (A.readSpatial z)
  rw [ambient,ambient,ambient,he,Along.cov,Along.cov,Along.cov,
    fderivWithin_add (ClosedData.unique A.time.1 _ hz) hf hg,add_apply,Pi.add_apply,map_add]
  abel

theorem nablaE_smul (hz : z ∈ D) (hF : A.IsSpatial F)
    (hf : DifferentiableWithinAt ℝ (A.components (A.Φ z) F) D z)
    {c : Base → ℝ} (hc : DifferentiableWithinAt ℝ c D z) (X : Base) :
    A.nablaE (fun y => c y • F y) z X =
      fderivWithin ℝ c D z X • F z + c z • A.nablaE F z X := by
  have he : A.components (A.Φ z) (fun y => c y • F y) =
      c • A.components (A.Φ z) F := funext fun _ => map_smul _ _ _
  have hh : A.ambient (fun y => c y • F y) z X =
      fderivWithin ℝ c D z X • A.components (A.Φ z) F z + c z • A.ambient F z X := by
    rw [ambient,ambient,he,Along.cov,Along.cov,
      fderivWithin_smul (ClosedData.unique A.time.1 _ hz) hc hf]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      show (c • A.components (A.Φ z) F) z = c z • A.components (A.Φ z) F z from rfl,
      map_smul,smul_add]
    abel
  rw [← A.readSpatial_ambient _ hz,hh,map_add,map_smul,map_smul,
    A.readSpatial_components hF hz,A.readSpatial_ambient _ hz]

def formComponents (a : M) (U : A.OneForm) (y : Base) :=
  (chartD I a (A.Φ y)).comp (U y)

theorem D_eval (hz : z ∈ D) {U : A.OneForm} (hU : A.IsSpatialForm U)
    (hu : DifferentiableWithinAt ℝ (A.formComponents (A.Φ z) U) D z)
    {Y : Base → Base} (hy : DifferentiableWithinAt ℝ Y D z) (X : Base) :
    A.D U z X (Y z) =
      A.nablaE (fun y => U y (Y y)) z X - U z (A.nabla Y z X) := by
  let L := A.formComponents (A.Φ z) U
  have ha : A.ambient (fun y => U y (Y y)) z X =
      A.ambient (fun y => U y (Y z)) z X + L z (fderivWithin ℝ Y D z X) := by
    have hc : A.components (A.Φ z) (fun y => U y (Y y)) = fun y => L y (Y y) := rfl
    have hd : A.components (A.Φ z) (fun y => U y (Y z)) = fun y => L y (Y z) := rfl
    have he : DifferentiableWithinAt ℝ L D z := hu
    rw [ambient,ambient,hc,hd,Along.cov,Along.cov,
      fderivWithin_clm_apply (ClosedData.unique A.time.1 _ hz) he hy,
      fderivWithin_clm_apply (ClosedData.unique A.time.1 _ hz) he (differentiableWithinAt_const _)]
    simp only [fderivWithin_const_apply,zero_apply,map_zero,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,add_apply,zero_add]
    abel
  have hr (v : Base) : A.readSpatial z (L z v) = U z v :=
    A.readSpatial_components (hU v) hz
  rw [Data.D,nabla,← A.readSpatial_ambient _ hz,← A.readSpatial_ambient _ hz,ha,map_add,hr,map_add]
  abel

end Curvature.Optical.Cylinder.Data
