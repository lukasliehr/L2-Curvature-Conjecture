import Curvature.Measure.Coarea.NullBoundary.Surface

/-!
# Columns of the restricted chart on a level sheet

Proposition 30.23(ii) (`sc:coarea:null-measures`). Insert a zero
variation of the level label. The derivative in the chart domain
is taken within the original time side, including at a time cap.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.SpacetimeChart

open NullSetting
open Bel.Boundary (column columns areaGram)
open Sobolev (axis)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t u : M → ℝ} {D : E ≃L[ℝ] (ℝ × ℝ) × Plane}

local notation "R" => (𝓡∂ 3)
local notation "B" => 𝓘(ℝ,SheetModel)

def insertD (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) : SheetModel →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := insertLabel D 0
    map_add' x y := by
      simp only [insertLabel]
      rw [← map_add]
      congr 1
      ext <;> simp
    map_smul' a x := by
      simp only [insertLabel,RingHom.id_apply]
      rw [← map_smul]
      congr 1
      ext <;> simp }

theorem insertD_apply (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (w : SheetModel) :
    insertD D w = D.symm (((packLevel.symm w).1,0),(packLevel.symm w).2) := rfl

theorem derivative_insert (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (s : ℝ) (w : SheetModel) :
    HasFDerivAt (insertLabel D s) (insertD D) w := by
  have he : insertLabel D s = fun y => insertD D y + D.symm ((0,s),0) := by
    funext y
    rw [insertLabel,insertD_apply,← map_add]
    congr 1
    ext <;> simp
  rw [he]
  exact (insertD D).hasFDerivAt.add_const _

theorem time_insertD (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (v : SheetModel) :
    timeRow D (insertD D v) = v 0 := by
  change (D (insertD D v)).1.1 = _
  rw [insertD_apply,D.apply_symm_apply]
  rfl

theorem space_insertD (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (i : Fin 2) :
    insertD D (axis i.succ) = free D (axis i) := by
  rw [insertD_apply,free_apply]
  have h₀ : (packLevel.symm (axis i.succ)).1 = 0 := by
    change (axis i.succ : SheetModel) 0 = 0
    simp [axis]
  have h₁ : (packLevel.symm (axis i.succ)).2 = axis i := by
    apply PiLp.ext
    intro k
    change (axis i.succ : SheetModel) k.succ = _
    simp [axis]
  rw [h₀,h₁]

variable (X : SpacetimeChart I J t u D)
    (s : ℝ) [Nonempty (Sheet u s)] (C : SheetAtlas I J t u D s)
    {w : SheetModel}

theorem level_column (hw : w ∈ (X.levelMap s).source) (v : SheetModel) :
    letI := C.charted
    column I Subtype.val (X.levelCoordinates s C) w v =
      X.metricCoordinates.paramD (insertLabel D s w) (insertD D v) := by
  letI := C.charted
  let Y := X.levelCoordinates s C
  have hd := derivative_insert D s w
  have he : EqOn (Subtype.val ∘ Y.toFun) (X.toFun ∘ insertLabel D s) Y.source :=
    fun _ hy => X.level_apply s hy
  have h₁ := (Y.parametrization w hw).mdifferentiableWithinAt one_ne_zero
  have h₂ := (X.parametrization _ hw).mdifferentiableWithinAt (by simp)
  have ha := hd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt (s := Y.source)
  have hm : MapsTo (insertLabel D s) Y.source X.source := fun _ hy => hy
  have hc := mfderivWithin_comp w h₂ ha hm (Y.source_unique w hw).uniqueMDiffWithinAt
  have H := mfderiv_comp_mfderivWithin w (C.inclusion.mdifferentiable (by simp) _)
    h₁ (Y.source_unique w hw).uniqueMDiffWithinAt
  have hcon := mfderivWithin_congr_of_mem (I := B) (I' := I) he hw
  rw [mfderivWithin_eq_fderivWithin,hd.hasFDerivWithinAt.fderivWithin (Y.source_unique w hw)] at hc
  exact DFunLike.congr_fun (H.symm.trans (hcon.trans hc)) v

theorem level_time (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t)
    (hw : w ∈ (X.levelMap s).source) (v : SheetModel) :
    letI := C.charted
    mvfderiv I t ((X.levelMap s).toFun w).val
      (column I Subtype.val (X.levelCoordinates s C) w v) = v 0 := by
  letI := C.charted
  erw [X.level_column s C hw,X.level_apply s hw]
  exact (X.row ht X.time hw _).trans (time_insertD _ _)

theorem level_area [FiniteDimensional ℝ E] (g : BilinearField I M) (hw : w ∈ (X.levelMap s).source) :
    letI := C.charted
    areaGram g Subtype.val (X.levelCoordinates s C) w =
      Chart.gram (X.areaForm g (insertLabel D s w)) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
  letI := C.charted
  ext i k
  rw [areaGram,Matrix.of_apply,columns,columns,Chart.gram_apply]
  change g ((X.levelMap s).toFun w).val _ _ = _
  erw [X.level_column s C hw,X.level_column s C hw,X.level_apply s hw]
  rw [space_insertD,space_insertD]
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rfl

end Curvature.Coarea.SpacetimeChart
