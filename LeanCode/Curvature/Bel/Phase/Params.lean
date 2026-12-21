import Curvature.Bel.Phase.Patch

/-!
# Common ambient and slice parametrizations

For `st:fd021-1:phase`, each product patch defines both an ambient
regular-level chart and a regular-level chart at every fixed time.
The spatial coordinate suppressed in these two charts is identical.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase.Patch

variable {R : OpticalChart} {P : Phase R} {v : ℝ} (C : Patch P v)

def spatialParam (t : ℝ) : (P.spatial t v).Param := by
  let f (z : ℝ × Plane) : ℝ × Param := (z.1,t,z.2)
  let g (x : ChartSpace) : ChartPoint := (t,x)
  let S := f ⁻¹' C.e.source
  let T := g ⁻¹' C.e.target
  let e (z : ℝ × Plane) := (C.e (f z)).2
  let d (x : ChartSpace) : ℝ × Plane := ((C.e.symm (g x)).1,(C.e.symm (g x)).2.2)
  have he (z) (hz : z ∈ S) : g (e z) = C.e (f z) := Prod.ext (C.time _ hz).symm rfl
  have hd (x) (hx : x ∈ T) : f (d x) = C.e.symm (g x) := by
    have hh := C.time _ (C.e.map_target hx)
    rw [C.e.right_inv hx] at hh
    exact Prod.ext rfl (Prod.ext hh rfl)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have ea : ContDiffOn ℝ ∞ e S := (C.smooth.comp hf.contDiffOn (mapsTo_preimage _ _)).snd
  have da : ContDiffOn ℝ ∞ d T := by
    have H := C.inverse.comp hg.contDiffOn (mapsTo_preimage _ _)
    exact H.fst.prodMk H.snd.snd
  let Y := {y : Plane | (t,y) ∈ C.Y}
  let A : OpenPartialHomeomorph (ℝ × Plane) ChartSpace := {
    source := S
    target := T
    toFun := e
    invFun := d
    map_source' := fun z hz => by
      change g (e z) ∈ C.e.target
      rw [he z hz]
      exact C.e.map_source hz
    map_target' := fun x hx => by
      change f (d x) ∈ C.e.source
      rw [hd x hx]
      exact C.e.map_target hx
    left_inv' := fun z hz => by
      unfold d
      rw [he z hz,C.e.left_inv hz]
    right_inv' := fun x hx => by
      unfold e
      rw [hd x hx,C.e.right_inv hx]
    open_source := C.e.open_source.preimage hf.continuous
    open_target := C.e.open_target.preimage hg.continuous
    continuousOn_toFun := ea.continuousOn
    continuousOn_invFun := da.continuousOn }
  refine ⟨A,C.ε,Y,C.pos,C.openY.preimage (continuous_const.prodMk continuous_id),
    ?_,(fun _ hx => C.target hx),ea,da,?_⟩
  · change f ⁻¹' C.e.source = _
    rw [C.source]
    rfl
  · intro z hz
    change P.defining v (g (e z)) = _
    rw [he z hz,C.level _ hz]

theorem spatialParam_coordinates (t : ℝ) (x : ChartSpace)
    (hx : x ∈ (C.spatialParam t).e.target) :
    (C.spatialParam t).e.symm x =
      ((P.spatial t v).f x,((LevelCoordinate.insert C.i).symm x).2) := by
  change ((C.e.symm (t,x)).1,(C.e.symm (t,x)).2.2) = _
  rw [C.coordinates _ hx]
  rfl

theorem spatialParam_X (t : ℝ) (y : Plane) :
    (C.spatialParam t).X y = (C.X (t,y)).2 := rfl

theorem spatialParam_target (t : ℝ) :
    (C.spatialParam t).e.target = (fun x => (t,x)) ⁻¹' C.e.target := rfl

theorem spatialParam_Y (t : ℝ) :
    (C.spatialParam t).Y = (fun y => (t,y)) ⁻¹' C.Y := rfl

private def rearrange : (ℝ × ChartSpace) ≃L[ℝ] (ℝ × Param) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr split.symm

def ambientParam : (P.ambient v).Param := by
  let e := rearrange.toHomeomorph.toOpenPartialHomeomorph.trans C.e
  have hs : e.source = rearrange ⁻¹' C.e.source := inter_eq_right.mpr (subset_univ _)
  have ht : e.target = C.e.target := inter_eq_left.mpr fun _ _ => mem_univ _
  refine ⟨e,C.ε,split.symm ⁻¹' C.Y,C.pos,C.openY.preimage split.symm.continuous,
    ?_,ht.le.trans C.target,?_,?_,?_⟩
  · rw [hs,C.source]; rfl
  · exact C.smooth.comp rearrange.contDiff.contDiffOn (fun _ hz => hz.2)
  · exact rearrange.symm.contDiff.comp_contDiffOn (C.inverse.mono ht.le)
  · intro z hz
    exact C.level _ hz.2

theorem ambientParam_coordinates (p : ChartPoint) (hp : p ∈ C.ambientParam.e.target) :
    C.ambientParam.e.symm p =
      ((P.ambient v).f p,split ((LevelCoordinate.insertSpatial C.i).symm p).2) := by
  change rearrange.symm (C.e.symm p) = _
  rw [C.coordinates _ hp.1]
  rfl

theorem ambientParam_X (y : ChartSpace) :
    C.ambientParam.X y = C.X (split.symm y) := rfl

theorem ambientParam_target : C.ambientParam.e.target = C.e.target :=
  inter_eq_left.mpr fun _ _ => mem_univ _

theorem ambientParam_Y : C.ambientParam.Y = split.symm ⁻¹' C.Y := rfl

end Curvature.Bel.Phase.Patch
