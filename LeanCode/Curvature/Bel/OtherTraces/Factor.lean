import Curvature.Bel.OtherTraces.Flat
import Curvature.Bel.BoundaryAlgebra
import Curvature.Bel.OpenData.Actions
import Curvature.Bel.Realization.Density
import Curvature.Geometry.Gram

/-!
# The lapse factor and the sign on the side of a comparison cut

Lemma 19.44 (`st:fd021-1:other-traces`). In the allowed chart the
time coordinate vector pairs with the unit normal to give minus the
lapse. This gives the density ratio even if the spatial part of that
vector is nonzero.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
open BoundaryAlgebra

variable (R : Region) {p : ChartPoint}

theorem leaf_det_pos (hp : p ∈ R.O) :
    0 < (Matrix.of fun i j : Spatial => R.g p (basis i.succ) (basis j.succ)).det := by
  let L := (ContinuousLinearMap.inr ℝ ℝ ChartSpace).toLinearMap
  let B := (R.g p).toBilinForm.comp L L
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he (i : Spatial) : L (e i) = basis i.succ := by
    rw [basis_succ]
    simp only [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hg : B.toMatrix e = Matrix.of fun i j : Spatial =>
      R.g p (basis i.succ) (basis j.succ) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply, ← he, ← he]
    rfl
  rw [← hg]
  apply gram_det_positive e B (fun u v => R.symm hp (L u) (L v))
  exact fun v hv => R.spatial_positive hp (X := L v) rfl fun hz =>
    hv (congrArg Prod.snd hz)

theorem spatial_span (hp : p ∈ R.O) :
    Submodule.span ℝ (range fun i : Spatial => basis i.succ) =
      LinearMap.ker (R.flat hp (R.T p)) := by
  let L := (ContinuousLinearMap.inr ℝ ℝ ChartSpace).toLinearMap
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he : (fun i : Spatial => basis i.succ) = L ∘ e := by
    funext i
    rw [basis_succ]
    simp only [Function.comp_apply, e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  rw [he, Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top]
  ext X
  rw [LinearMap.mem_ker, R.flat_apply, R.spatial_iff hp]
  exact ⟨by rintro ⟨u,rfl⟩; rfl, fun h => ⟨X.2, Prod.ext h.symm rfl⟩⟩

/-- Coordinate four-volume is the lapse times the leaf volume. -/
theorem leaf_factor (hp : p ∈ R.O) : R.density p = R.n p * R.leafDensity p := by
  let Y : Spatial → ChartPoint := fun i => basis i.succ
  let L := R.flat hp
  have he : Fin.cons (basis 0) Y = (⇑basis : Slot → ChartPoint) := by
    funext i; cases i using Fin.cases <;> rfl
  have hh : R.density p = weight L (basis 0) Y := by
    unfold weight
    dsimp only
    have H : Chart.gram (R.g p) basis = Matrix.of fun i j => L (basis i) (basis j) := by
      ext i j
      rw [Chart.gram_apply]
      rfl
    rw [he, density, H]
  have hd : finrank ℝ ChartPoint = 4 := by
    norm_num [ChartPoint, ChartSpace, Sobolev.Domain, finrank_prod]
  have hu : L (R.T p) (R.T p) = -1 := R.unit p hp
  have hy (i) : L (R.T p) (Y i) = 0 := LinearMap.mem_ker.mp
    ((R.spatial_span hp).le (Submodule.subset_span (mem_range_self i)))
  have ht : L (R.T p) (basis 0) = -R.n p := by
    rw [basis_zero, show L (R.T p) _ = _ from R.normal p hp (1,0), mul_one]
  rw [hh, weight_eq _ basis.orientation hd,
    insertion_pairing L basis.orientation _ _ _ _ (R.spatial_span hp) hu,
    ht, neg_neg, abs_mul, abs_of_pos (R.lapse p hp).1, ← weight_eq L _ hd,
    weight_spacelike L _ _ hu hy (R.leaf_det_pos hp).le]
  rfl

theorem leafDensity_continuous : ContinuousOn R.leafDensity R.O := by
  refine (R.smooth_density.smoothOn.continuousOn.div R.smoothn.smoothOn.continuousOn
    (fun p hp => (R.lapse p hp).1.ne')).congr fun p hp => ?_
  rw [Pi.div_apply,R.leaf_factor hp,mul_div_cancel_left₀ _ (R.lapse p hp).1.ne']

theorem future_normal (hp : p ∈ R.O) : R.futureCausal p (R.T p) := by
  have hn := (R.unit p hp).trans_lt neg_one_lt_zero
  exact ⟨fun h => by simp [h] at hn, hn.le, hn⟩

theorem future_side (hp : p ∈ R.side) :
    R.futureCausal p (sideGradient R.toShape R.g p) := by
  have hn := R.side_timelike p hp
  exact ⟨fun h => by simp [h] at hn, hn.le, R.side_future p hp⟩

end Region

namespace OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P)

theorem side_trace (hn : ∀ p ∈ R.O, ∀ X, R.futureCausal p X → 0 ≤ P p X) :
    (∫ p in A.data.face c.side, max (A.data.action c.side A.V p) 0 ∂A.data.σ c.side) = 0 := by
  refine Eq.trans (setIntegral_congr_fun (A.data.compact_face c.side).measurableSet
    (g := fun _ => 0) ?_) (by simp)
  intro p hp
  have ho := A.face_O hp
  have hs : p ∈ R.side := (A.face_side.le hp).2
  dsimp only
  rw [A.action_side hp, max_eq_right]
  exact neg_nonpos.mpr (mul_nonneg (R.density_pos ho).le (hn _ ho _ (R.future_side hs)))

end OpenData
end Curvature.Bel
