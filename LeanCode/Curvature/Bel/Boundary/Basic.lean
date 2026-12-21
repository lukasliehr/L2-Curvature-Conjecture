import Curvature.Bel.BoundaryAlgebra
import Curvature.Bel.Cutoff
import Curvature.Geometry.BorelNorm.Along
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Transverse volume on a parametrized hypersurface

For `st:bel:boundary`, work directly with the tangent maps of
an immersion. The normal covector cuts out the tangent hyperplane
in each fibre, including points on a face. Its dual vector may be
null. Coordinate continuity is required only on the ambient charts.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

open BoundaryAlgebra
open Sobolev (axis)

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}

abbrev Along (J : ModelWithCorners ℝ F K) (j : M → N) := ∀ p : M, TangentSpace J (j p)

def ContinuousAlong (J : ModelWithCorners ℝ F K) (j : M → N) (V : Along J j) : Prop :=
  ∀ a : N, ContinuousOn (fun p => chartD J a (j p) (V p)) (j ⁻¹' (extChartAt J a).source)

variable [FiniteDimensional ℝ F] [IsManifold J 1 N]
    {W V X : Along J j}

/-- The tangent hyperplane description used for both types of hypersurface. -/
structure Surface (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    [IsManifold J 1 N] (g : BilinearField J N) (j : M → N) (W : Along J j) : Prop where
  dim : finrank ℝ F = 4
  lorentz : IsLorentzian J g
  smooth : ContMDiff I J ∞ j
  immersion : ∀ p, Function.Injective (mfderiv I J j p)
  tangent : ∀ p, LinearMap.range (mfderiv I J j p).toLinearMap =
    LinearMap.ker (lorentz.toSmoothMetric.flat (j p) (W p))
  continuous : ContinuousAlong J j W

structure Normalized (g : BilinearField J N) (W V : Along J j) : Prop where
  continuous : ContinuousAlong J j V
  pairing : ∀ p, g (j p) (W p) (V p) = -1

def transverse (g : BilinearField J N) (W X : Along J j) (p : M) : TangentSpace J (j p) :=
  -(g (j p) (W p) (X p))⁻¹ • X p

def column (J : ModelWithCorners ℝ F K) (j : M → N) (C : MetricCoordinates I M) (x : E) :
    E →L[ℝ] TangentSpace J (j (C.toFun x)) :=
  (mfderiv I J j (C.toFun x)).comp (C.paramD x)

def columns (J : ModelWithCorners ℝ F K) (j : M → N) (C : MetricCoordinates I M) (x : E) :
    Spatial → TangentSpace J (j (C.toFun x)) :=
  fun i => column J j C x (axis i)

namespace Surface

variable (h : Surface I J g j W) (C : MetricCoordinates I M)
    {x : E}

def density (V : Along J j) (x : E) : ℝ :=
  weight (h.lorentz.toSmoothMetric.flat (j (C.toFun x))) (V (C.toFun x)) (columns J j C x)

include h

theorem dimension (p : N) : finrank ℝ (TangentSpace J p) = 4 :=
  (tangent_finrank p).trans h.dim

theorem pair_continuous (hV : ContinuousAlong J j V) :
    Continuous (fun p => g (j p) (W p) (V p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let U := j ⁻¹' (extChartAt J (j p)).source
  have ho : IsOpen U := (isOpen_extChartAt_source _).preimage h.smooth.continuous
  have hp : p ∈ U := mem_extChartAt_source _
  have hc : ContinuousOn (fun p => g (j p) (W p) (V p)) U := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact BorelNorm.continuous_pair h.lorentz.toSmoothMetric
      (h.smooth.continuous.comp continuous_subtype_val) (j p) (fun u : U => u.property)
      (fun u => W u.val) (fun u => V u.val) (h.continuous _).restrict (hV _).restrict
  exact hc.continuousAt (ho.mem_nhds hp)

theorem normalized (hX : ContinuousAlong J j X) (hx : ∀ p, g (j p) (W p) (X p) ≠ 0) :
    Normalized g W (transverse g W X) := by
  refine ⟨fun a => ?_,fun p => normalize_pairing
    (h.lorentz.toSmoothMetric.flat (j p)) (X p) (W p) (hx p)⟩
  simp only [transverse,map_smul]
  exact ((h.pair_continuous hX).inv₀ hx).neg.continuousOn.smul (hX a)

theorem column_injective (hx : x ∈ C.source) : Function.Injective (column J j C x) :=
  (h.immersion _).comp (C.paramD_injective hx)

theorem independent (hx : x ∈ C.source) : LinearIndependent ℝ (columns J j C x) := by
  have he : columns J j C x = (column J j C x).toLinearMap ∘ basis.toBasis := by
    funext i
    simp [columns,basis,axis]
  rw [he]
  exact basis.toBasis.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (h.column_injective C hx))

theorem span (hx : x ∈ C.source) :
    Submodule.span ℝ (range (columns J j C x)) =
      LinearMap.ker (h.lorentz.toSmoothMetric.flat (j (C.toFun x)) (W (C.toFun x))) := by
  have he : columns J j C x = (column J j C x).toLinearMap ∘ basis.toBasis := by
    funext i
    simp [columns,basis,axis]
  rw [he,Set.range_comp,← Submodule.map_span,basis.toBasis.span_eq,Submodule.map_top,← h.tangent]
  change LinearMap.range ((mfderiv I J j (C.toFun x)).toLinearMap.comp (C.paramD x).toLinearMap) = _
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr (C.paramD_surjective hx),Submodule.map_top]

theorem density_pos (hv : Normalized g W V) (hx : x ∈ C.source) : 0 < h.density C V x := by
  apply weight_pos _ (h.dimension _)
  apply transverse_independent _ _ _ _ (h.span C hx) (h.independent C hx)
  exact (hv.pairing _).trans_ne (by norm_num)

theorem density_eq (hx : x ∈ C.source) (hv : g (j (C.toFun x)) (W (C.toFun x)) (V (C.toFun x)) = -1)
    (hu : g (j (C.toFun x)) (W (C.toFun x)) (X (C.toFun x)) = -1) :
    h.density C V x = h.density C X x := by
  letI := tangent_finite J (j (C.toFun x))
  exact weight_eq_of_pairing _ (h.dimension _) _ _ _ _ (h.span C hx) hv hu

theorem signed (hv : Normalized g W V) (hx : x ∈ C.source) :
    let p := C.toFun x
    let L := h.lorentz.toSmoothMetric.flat (j p)
    ∀ o : Orientation ℝ (TangentSpace J (j p)) Slot, ∀ A Z : TangentSpace J (j p),
      (g (j p) (W p) A < 0 → signedDensity L o A Z (columns J j C x) =
        -g (j p) Z (W p) * h.density C V x) ∧
      (0 < g (j p) (W p) A → signedDensity L o A Z (columns J j C x) =
        g (j p) Z (W p) * h.density C V x) := by
  intro p L o A Z
  letI := tangent_finite J (j p)
  exact signed_density L o (h.dimension _) A Z _ _ _ (h.span C hx) (hv.pairing p)
    (h.lorentz.symm _)

end Surface
end Curvature.Bel.Boundary
