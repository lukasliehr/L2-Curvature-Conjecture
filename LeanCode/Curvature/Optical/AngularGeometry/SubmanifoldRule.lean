import Curvature.Optical.AngularGeometry.SubmanifoldConnection

/-!
# Projection of the restricted connection to a spacelike submanifold

`st:fm114-1:metric-projection`, submanifolds. The tangent spaces of `P` form a smooth subfamily of
`TN|_P`. The general projection of the restricted ambient connection to this subfamily is the
Levi-Civita connection of the induced metric, as an identity of operators on tangent fields of `P`.
-/

open Module Finset Function Filter Bundle Set
open scoped Matrix Topology Manifold ContDiff
noncomputable section

namespace Curvature.Optical.AngularGeometry.Along

open Chart InducedConnection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {P N : Type*} [TopologicalSpace P] [TopologicalSpace N] [ChartedSpace H P] [ChartedSpace K N]
    {h : BilinearField J N} {j : P → N} {p : P} [FiniteDimensional ℝ E]

variable (I J j) in
/-- The tangent spaces of `P` as subspaces of `TN|_P`. -/
def tangentSpaces (q : P) : Submodule ℝ (TangentSpace J (j q)) :=
  LinearMap.range (mfderiv I J j q).toLinearMap

/-- A tangent vector of `P` as an element of the subspace. -/
def push (q : P) (v : TangentSpace I q) : tangentSpaces I J j q := ⟨mfderiv I J j q v,⟨v,rfl⟩⟩

instance (q : P) : FiniteDimensional ℝ (tangentSpaces I J j q) :=
  haveI : FiniteDimensional ℝ (TangentSpace I q) := ‹FiniteDimensional ℝ E›
  inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (mfderiv I J j q).toLinearMap))

theorem push_injective (hg : SmoothMetric I (inducedField I J j h)) (q : P) :
    Injective (mfderiv I J j q) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => hg.nondegenerate q ?_
  rw [map_zero]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [inducedField_apply,hv,map_zero]
  rfl

theorem tangent_nondegenerate (hg : SmoothMetric I (inducedField I J j h)) (q : P) :
    AngularGeometry.Nondegenerate ((ContinuousLinearMap.coeLM ℝ).comp (h (j q)).toLinearMap)
      (tangentSpaces I J j q) := by
  rintro _ ⟨v,rfl⟩ hv
  have h₀ : v = 0 := by
    refine hg.nondegenerate q (ContinuousLinearMap.ext fun w => ?_)
    rw [map_zero]
    exact hv _ ⟨w,rfl⟩
  rw [h₀]
  exact map_zero _

variable [FiniteDimensional ℝ F] [IsManifold I ∞ P] [IsManifold J ∞ N]
    [I.Boundaryless]

/-- The coordinate fields give a local frame of differentiable sections of `TP`. -/
theorem tangent_frame (hg : SmoothMetric I (inducedField I J j h)) (hh : SmoothMetric J h)
    (hj : ContMDiff I J ∞ j) (u : TangentSpace I p) :
    ∃ (k : ℕ) (s : Fin k → ∀ q, TangentSpace J (j q)) (s' : Fin k → TangentSpace J (j p)),
      (∀ i, (rule hh ((hj p).mdifferentiableAt (by simp)) u).has (s i) (s' i)) ∧
        ∀ᶠ q in 𝓝 p, LinearIndependent ℝ (fun i => s i q) ∧
          Submodule.span ℝ (Set.range fun i => s i q) = tangentSpaces I J j q := by
  let b := finBasis ℝ E
  let e (i : Fin (finrank ℝ E)) (q : P) : TangentSpace I q := (chartD I p q).inverse (b i)
  have he (i : Fin (finrank ℝ E)) :
      MDifferentiableAt I 𝓘(ℝ,E) (entry I (id : P → P) p (e i)) p := by
    refine (mdifferentiableAt_const (c := b i)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) p] with q hq
    exact (chartD_invertible I hq).self_apply_inverse _
  refine ⟨finrank ℝ E,fun i q => mfderiv I J j q (e i q),_,fun i =>
    ⟨(push_derivative hg hh hj (he i) u).1,rfl⟩,?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) p] with q hq
  have hL := chartD_invertible I hq
  let T : E →ₗ[ℝ] TangentSpace J (j q) :=
    (mfderiv I J j q).toLinearMap ∘ₗ (chartD I p q).inverse.toLinearMap
  have hT : Injective T := (push_injective hg q).comp fun v w hv =>
    (hL.self_apply_inverse v).symm.trans ((congrArg (chartD I p q) hv).trans
      (hL.self_apply_inverse w))
  refine ⟨b.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hT),?_⟩
  change Submodule.span ℝ (Set.range (T ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨chartD I p q v,congrArg (mfderiv I J j q) (hL.inverse_apply_self v)⟩

/-- The projected restricted connection on `TP`. -/
def tangentRule (hg : SmoothMetric I (inducedField I J j h)) (hh : SmoothMetric J h)
    (hj : ContMDiff I J ∞ j) (u : TangentSpace I p) :
    MetricRule (Direction.tangent I u) (fun q => tangentSpaces I J j q) :=
  (rule hh ((hj p).mdifferentiableAt (by simp)) u).project (tangentSpaces I J j)
    (tangent_nondegenerate hg) (tangent_frame hg hh hj u)

/-- `π_{TP} D_u Y = ∇^P_u Y` for tangent fields `Y` of a spacelike submanifold `P`. The left side is
the projection of the restricted ambient Levi-Civita connection and the right side is the
Levi-Civita connection of the induced metric. -/
theorem submanifold_connection (hh : SmoothMetric J h) (hj : ContMDiff I J ∞ j)
    (hp : ∀ q u, u ≠ 0 → 0 < inducedField I J j h q u u) :
    ∃ hg : IsRiemannian I (inducedField I J j h), ∀ (p : P) (u : TangentSpace I p)
      (Y : ∀ q : P, TangentSpace I q), MDifferentiableAt I I.tangent (T% Y) p →
        (tangentRule hg.toSmoothMetric hh hj u).has (fun q => push q (Y q))
          (push p (hg.toSmoothMetric.vectorDerivative Y p u)) := by
  have hg := induced_metric hh hj hp
  refine ⟨hg,fun p u Y hY => ?_⟩
  have hd := push_derivative hg.toSmoothMetric hh hj ((smooth_iff mdifferentiableAt_id Y).mp hY) u
  refine ⟨_,⟨hd.1,rfl⟩,(orthogonalProjection_unique _ ?_).symm⟩
  rintro ⟨_,v,rfl⟩
  rw [← hd.2]
  exact projection_normal hg.toSmoothMetric p _ v

end Curvature.Optical.AngularGeometry.Along
