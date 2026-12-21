import Curvature.Measure.Coarea.SpacetimeChart.Sheet

/-!
# Restricting any adapted chart to the u-level

In st:coarea:spacetime-chart, keep time and the two free variables
and insert the level label. The resulting coordinates on the actual
hypersurface are smooth at all original points, including a face.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.SpacetimeChart
open NullSetting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t u : M → ℝ} {s : ℝ} {D : E ≃L[ℝ] (ℝ × ℝ) × Plane}
    {p : Sheet u s}


local notation "R" => (𝓡∂ 3)
local notation "B" => 𝓘(ℝ,SheetModel)

def insertLabel (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (s : ℝ) (w : SheetModel) : E :=
  D.symm (((packLevel.symm w).1,s),(packLevel.symm w).2)

def keepTime (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (y : E) : SheetModel :=
  packLevel ((D y).1.1,(D y).2)

theorem insertLabel_smooth (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (s : ℝ) :
    ContDiff ℝ ∞ (insertLabel D s) := by
  unfold insertLabel
  fun_prop

theorem keepTime_smooth (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) : ContDiff ℝ ∞ (keepTime D) := by
  unfold keepTime
  fun_prop

theorem insertLabel_keep {y : E} (hy : labelRow D y = s) :
    insertLabel D s (keepTime D y) = y := by
  change (D y).1.2 = s at hy
  rw [insertLabel,keepTime,packLevel.symm_apply_apply]
  simp only [← hy,Prod.mk.eta,D.symm_apply_apply]

theorem keepTime_insert (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (s : ℝ) (w : SheetModel) :
    keepTime D (insertLabel D s w) = w := by
  rw [keepTime,insertLabel,D.apply_symm_apply]
  exact packLevel.apply_symm_apply _

variable (X : SpacetimeChart I J t u D)

theorem insert_mem {w : SheetModel} (hw : insertLabel D s w ∈ X.source) :
    X.toFun (insertLabel D s w) ∈ range (Subtype.val : Sheet u s → M) := by
  have he : u (X.toFun (insertLabel D s w)) = s := by
    rw [X.label _ hw]
    change (D (insertLabel D s w)).1.2 = s
    rw [insertLabel,D.apply_symm_apply]
  exact ⟨⟨_,he⟩,rfl⟩

theorem insert_coord (hp : p.val ∈ X.target) :
    insertLabel D s (keepTime D (X.invFun p.val)) = X.invFun p.val :=
  insertLabel_keep ((X.inv_label hp).trans p.property)

variable (s : ℝ) [Nonempty (Sheet u s)]

def levelMap : PartialEquiv SheetModel (Sheet u s) where
  source := insertLabel D s ⁻¹' X.source
  target := Subtype.val ⁻¹' X.target
  toFun w := Function.invFun Subtype.val (X.toFun (insertLabel D s w))
  invFun x := keepTime D (X.invFun x.val)
  map_source' y hy := by
    rw [mem_preimage, Function.invFun_eq (X.insert_mem hy)]
    exact X.map_source' hy
  map_target' x hx := by
    rw [mem_preimage,X.insert_coord hx]
    exact X.map_target' hx
  left_inv' y hy := by
    rw [Function.invFun_eq (X.insert_mem hy), X.left_inv' hy,keepTime_insert]
  right_inv' x hx := by
    rw [X.insert_coord hx, X.right_inv' hx, Function.leftInverse_invFun
      (Subtype.val_injective) x]

theorem level_source : (X.levelMap s).source =
    insertLabel D s ⁻¹' X.W ∩ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ⁻¹' J.carrier := by
  change insertLabel D s ⁻¹' X.source = _
  rw [X.source_eq]
  ext w
  have he : timeRow D (insertLabel D s w) = w 0 := by
    change (D (insertLabel D s w)).1.1 = w 0
    rw [insertLabel,D.apply_symm_apply]
    rfl
  simp only [mem_preimage, mem_inter_iff, he]
  rfl

theorem level_apply {w : SheetModel} (hw : w ∈ (X.levelMap s).source) :
    ((X.levelMap s).toFun w).val = X.toFun (insertLabel D s w) :=
  Function.invFun_eq (X.insert_mem hw)

variable {D' : E ≃L[ℝ] (ℝ × ℝ) × Plane} (C : SheetAtlas I J t u D' s)

theorem level_smooth : letI := C.charted
    ContMDiffOn B R ∞ (X.levelMap s).toFun (X.levelMap s).source := by
  letI := C.charted
  apply C.corestrict
  exact (X.parametrization.comp (insertLabel_smooth D s).contMDiff.contMDiffOn
    (mapsTo_preimage _ _)).congr (fun _ hw => X.level_apply s hw)

theorem coord_smooth : letI := C.charted
    ContMDiffOn R B ∞ (X.levelMap s).invFun (X.levelMap s).target := by
  letI := C.charted
  exact (keepTime_smooth D).contMDiff.comp_contMDiffOn
    (X.coordinates.comp C.inclusion.contMDiffOn fun _ hx => hx)

def levelCoordinates : letI := C.charted
    MetricCoordinates R (Sheet u s) := by
  letI := C.charted
  refine ⟨X.levelMap s, ?_, ?_, X.target_open.preimage continuous_subtype_val,
    (X.level_smooth s C).of_le (by simp), (X.coord_smooth s C).of_le (by simp)⟩
  · rw [X.level_source]
    letI := borel SheetModel
    letI : BorelSpace SheetModel := ⟨rfl⟩
    exact (X.open_W.preimage (insertLabel_smooth D s).continuous).measurableSet.inter
      (J.connected.measurableSet.preimage (EuclideanSpace.proj _).continuous.measurable)
  · rw [X.level_source]
    refine unique_time_side J _ (fun r => ⟨packLevel (r,0),rfl⟩)
      (X.open_W.preimage (insertLabel_smooth D s).continuous)

end Curvature.Coarea.SpacetimeChart
