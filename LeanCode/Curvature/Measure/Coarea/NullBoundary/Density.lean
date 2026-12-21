import Curvature.Measure.Coarea.NullBoundary.Columns

/-!
# Identifying the boundary weight with lapse times area

Proposition 30.23(ii) (`sc:coarea:null-measures`). The time column and
the lapse times the generator have the same clock derivative. Their
difference lies in the span of the two remaining columns. The null
Gram identity then computes the weight in the original coordinates.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.NullSetting

open SpacetimeChart
open Bel.Boundary (column columns areaGram)
open Sobolev (axis)

private theorem time_column_span {W : Type*} [AddCommGroup W] [Module ℝ W]
    (A : SheetModel →ₗ[ℝ] W) {v : SheetModel} (hv : v 0 = 1) :
    A (axis 0) - A v ∈ Submodule.span ℝ ({A (axis 1),A (axis 2)} : Set W) := by
  have he := congrArg A (Sobolev.sum_coord_axis v).symm
  rw [Fin.sum_univ_three,hv,one_smul,map_add,map_add,map_smul,map_smul] at he
  rw [he,add_assoc,sub_add_cancel_left]
  exact Submodule.neg_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M]
local notation "R" => (𝓡∂ 3)

variable (ho : h.Optical) (s : ℝ) [Nonempty (Sheet u s)]
    (X : SpacetimeChart I J t u h.spacetimeSplit) {w : SheetModel}

include ho in
theorem level_span (hw : w ∈ (X.levelMap s).source) :
    letI := (h.atlas s).charted
    let p := ((X.levelCoordinates s (h.atlas s)).toFun w).val
    let Y := columns I Subtype.val (X.levelCoordinates s (h.atlas s)) w
    Y 0 - h.n p • h.L p ∈ Submodule.span ℝ ({Y 1,Y 2} : Set (TangentSpace I p)) := by
  letI := (h.atlas s).charted
  let C := X.levelCoordinates s (h.atlas s)
  let q := (X.levelMap s).toFun w
  obtain ⟨z,hz⟩ := (h.tangent_generators ho s q).2
  obtain ⟨v,hv⟩ := C.paramD_surjective hw z
  let A := column I Subtype.val C w
  have ha : A v = h.n q.val • h.L q.val :=
    (congrArg (mfderiv R I Subtype.val q) hv).trans hz
  have ht : mvfderiv I t q.val (A v) = v 0 := X.level_time s (h.atlas s) h.clock hw v
  rw [ha,h.lapse_L_time] at ht
  have H := time_column_span A.toLinearMap ht.symm
  rw [show A.toLinearMap v = _ from ha] at H
  exact H

theorem boundary_density (hw : w ∈ (X.levelMap s).source) :
    letI := (h.atlas s).charted
    (h.boundarySurface ho s).density (X.levelCoordinates s (h.atlas s))
      (fun p => h.T p.val) w =
        h.n ((X.levelMap s).toFun w).val * X.Jarea g (insertLabel h.spacetimeSplit s w) := by
  letI := (h.atlas s).charted
  let C := X.levelCoordinates s (h.atlas s)
  let q := (X.levelMap s).toFun w
  let p := q.val
  let Y := columns I Subtype.val C w
  let L := h.metric.toSmoothMetric.flat p
  letI := tangent_finite I p
  have ht (i : Fin 2) : g p (h.T p) (Y i.succ) = 0 := by
    apply (h.T_perp_iff p _).mpr
    exact (X.level_time s (h.atlas s) h.clock hw (axis i.succ)).trans (by simp [axis])
  have hl (i : Fin 2) : g p (h.L p) (Y i.succ) = 0 :=
    (h.boundarySurface ho s).orthogonal q _
  have he : Y = ![Y 0,Y 1,Y 2] := by funext i; fin_cases i <;> rfl
  have hf : (fun i : Fin 2 => Y i.succ) = ![Y 1,Y 2] := by funext i; fin_cases i <;> rfl
  have hB : areaGram g Subtype.val C w =
      Matrix.of (fun i j : Fin 2 => L (![Y 1,Y 2] i) (![Y 1,Y 2] j)) := by
    rw [← hf]
    rfl
  have hd : 0 ≤ (areaGram g Subtype.val C w).det := by
    rw [show areaGram g Subtype.val C w = _ from X.level_area s (h.atlas s) g hw]
    exact (Real.sqrt_pos.mp (X.Jarea_pos h (show insertLabel h.spacetimeSplit s w ∈ X.source
      from hw))).le
  have hj : X.Jarea g (insertLabel h.spacetimeSplit s w) =
      Real.sqrt (areaGram g Subtype.val C w).det :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt A.det)
      (X.level_area s (h.atlas s) g hw).symm
  rw [hB] at hd hj
  change Bel.BoundaryAlgebra.weight L (h.T p) Y = h.n p * _
  rw [hj,he]
  exact Bel.BoundaryAlgebra.weight_null L ((h.boundarySurface ho s).dimension p)
    (h.T p) (h.L p) (Y 0) (Y 1) (Y 2) (h.n p)
    (h.T_unit p) (h.L_null p) ((h.metric.symm p _ _).trans (h.L_T p))
    (ht 0) (ht 1) (hl 0) (hl 1) (h.metric.symm p) (h.n_pos p)
    (h.level_span ho s X hw) hd

end Curvature.Coarea.NullSetting
