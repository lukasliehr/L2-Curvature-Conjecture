import Curvature.Bel.Boundary.Area

/-!
# The embedded spatial slices of a null hypersurface

For `st:bel:boundary` (c), compute the induced metric using the
actual slice parametrization. The two chart columns of the area
matrix are its derivatives, in the order of the spatial variables.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

open Sobolev (axis)

local notation "P" => 𝓘(ℝ,Plane)
local notation "S" => 𝓘(ℝ,E)
abbrev planeBasis := EuclideanSpace.basisFun (Fin 2) ℝ

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W T : Along J j}
    {t n : M → ℝ} {p : M}

namespace Adapted

def includeSpace : Plane →L[ℝ] E :=
  (prependTime 2).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Plane)

theorem includeSpace_axis (i : Fin 2) : includeSpace (axis i) = axis i.succ := by
  ext j
  cases j using Fin.cases with
  | zero =>
    have h : includeSpace (axis i) 0 = 0 := prependTime_first _ _
    simp [h,axis] at *
  | succ j =>
    have hh : includeSpace (axis i) (Fin.natAdd 1 j) = axis i j :=
      concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr 0) _ _
    rw [show j.succ = Fin.natAdd 1 j from by fin_cases j <;> rfl,hh]
    have he : Fin.natAdd 1 j = j.succ := by fin_cases j <;> rfl
    simp [he,axis]

variable (C : Adapted I p t) {r : ℝ} {y : Plane}

theorem slice_derivative (hr : r ∈ Ioo C.a C.b) (hy : y ∈ C.Y) (u : Plane) :
    mfderiv P I (C.param r) y u =
      C.coordinates.paramD (prependTime 2 (r,y)) (includeSpace u) := by
  let f := fun y : Plane => prependTime 2 (r,y)
  have he : C.param r = C.coordinates.toFun ∘ f :=
    funext fun _ => (C.param_eq _).symm
  have hf : HasFDerivAt f includeSpace y :=
    (prependTime 2).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) r y).prodMk (hasFDerivAt_id _))
  have hz : f y ∈ C.coordinates.source := C.source_mem ⟨hr,hy⟩
  have hd := (C.coordinates.parametrization.contMDiffAt
    (C.source_open.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have H := mfderiv_comp y hd hf.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hf.fderiv,← he] at H
  rw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds (C.source_open.mem_nhds hz)]
  exact DFunLike.congr_fun H u

omit [FiniteDimensional ℝ F] [IsManifold J 1 N] in
theorem slice_gram (hr : r ∈ Ioo C.a C.b) (hy : y ∈ C.Y) (g : BilinearField J N) (j : M → N) :
    Chart.gram (inducedField P I (C.param r) (inducedField I J j g) y) planeBasis.toBasis =
      areaGram g j C.coordinates (prependTime 2 (r,y)) := by
  ext i k
  rw [Chart.gram_apply]
  simp only [planeBasis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change inducedField I J j g (C.param r y)
    (mfderiv P I (C.param r) y (axis i)) (mfderiv P I (C.param r) y (axis k)) = _
  let V (i : Spatial) : E := C.coordinates.paramD (prependTime 2 (r,y)) (axis i)
  have he (i : Fin 2) : (mfderiv P I (C.param r) y (axis i) : E) = V i.succ :=
    (C.slice_derivative hr hy (axis i)).trans
      (congrArg (C.coordinates.paramD (prependTime 2 (r,y))) (includeSpace_axis i))
  refine (congrArg₂ (fun u v : E => inducedField I J j g (C.param r y) u v) (he i) (he k)).trans ?_
  exact congrArg (fun q => inducedField I J j g q (V i.succ) (V k.succ)) (C.param_eq (r,y)).symm

end Adapted

namespace Slicing

variable (σ : Slicing I g W T t n) (h : Surface I J g j W)
    (C : Adapted I p t) {r : ℝ} {y : Plane}

include σ h

theorem leaf_positive (hr : r ∈ Ioo C.a C.b) (hy : y ∈ C.Y) (u : Plane) (hu : u ≠ 0) :
    0 < inducedField P I (C.param r) (inducedField I J j g) y u u := by
  let q := C.param r y
  let v := mfderiv P I (C.param r) y u
  have hv : v ≠ 0 := (map_ne_zero_iff _ (C.param_injective hr hy)).mpr hu
  have ht : mvfderiv I t q v = 0 := by
    have hc := (C.param_smooth hr).contMDiffAt (C.openY.mem_nhds hy)
    have he : t ∘ C.param r =ᶠ[𝓝 y] fun _ => r :=
      (C.openY.eventually_mem hy).mono fun _ hz => C.level hr hz
    have hh := he.mfderiv_eq (I := P) (I' := 𝓘(ℝ,ℝ))
    rw [mfderiv_comp y (σ.smooth.mdifferentiable (by simp) _) (hc.mdifferentiableAt (by simp)),
      mfderiv_const] at hh
    exact DFunLike.congr_fun hh u
  have ho : g (j q) (T q) (mfderiv I J j q v) = 0 := by rw [σ.clock,ht,mul_zero]
  exact orthogonal_positive h.lorentz (σ.unit q) ho
    ((map_ne_zero_iff _ (h.immersion q)).mpr hv)

theorem leaf_area (hr : r ∈ Ioo C.a C.b) (hy : y ∈ C.Y) :
    metricDensity planeBasis (inducedField P I (C.param r) (inducedField I J j g) y) =
      area g j C (r,y) := by
  have hpos := (σ.area_positive h C (C.source_mem (z := (r,y)) ⟨hr,hy⟩)).det_pos
  rw [metricDensity,C.slice_gram hr hy,abs_of_pos hpos]
  rfl

end Slicing
end Curvature.Bel.Boundary
