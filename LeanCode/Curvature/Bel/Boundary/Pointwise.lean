import Curvature.Bel.Boundary.Spacelike

/-!
# Pointwise spacelike density without a choice of normal extension

For part (a) of `st:bel:boundary`, the chosen future unit normal
can be used one point at a time. Orthogonality to the immersion
and the dimension count give the full tangent hyperplane. This
also identifies the chart density at a boundary point.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

open BoundaryAlgebra
open Sobolev (axis)

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {p : M}

theorem normal_hyperplane [IsManifold I 1 M] (hd : finrank ℝ F = 4) (hg : IsLorentzian J g)
    (hi : Function.Injective (mfderiv I J j p)) {u : TangentSpace J (j p)}
    (hu : g (j p) u u = -1) (ho : ∀ v, g (j p) u (mfderiv I J j p v) = 0) :
    LinearMap.range (mfderiv I J j p).toLinearMap =
      LinearMap.ker (hg.toSmoothMetric.flat (j p) u) := by
  let L := hg.toSmoothMetric.flat (j p) u
  letI := tangent_finite J (j p)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact ho v
  · have hs : Function.Surjective L := by
      intro r
      refine ⟨(-r) • u,?_⟩
      rw [map_smul,show L u = -1 from hu,smul_eq_mul,neg_mul_neg,mul_one]
    have hr := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,tangent_finrank,hd] at hr
    rw [LinearMap.finrank_range_of_inj (f := (mfderiv I J j p).toLinearMap) hi,tangent_finrank]
    change finrank ℝ (LinearMap.ker L) ≤ finrank ℝ E
    simp [E]
    omega

theorem spacelike_at [IsManifold I 1 M] (hd : finrank ℝ F = 4) (hg : IsLorentzian J g)
    (C : MetricCoordinates I M) {x : E} (hx : x ∈ C.source)
    (hi : Function.Injective (mfderiv I J j (C.toFun x)))
    (u : TangentSpace J (j (C.toFun x))) (hu : g (j (C.toFun x)) u u = -1)
    (ho : ∀ v, g (j (C.toFun x)) u (mfderiv I J j (C.toFun x) v) = 0) :
    let q := j (C.toFun x)
    let L := hg.toSmoothMetric.flat q
    let d := C.density basis (inducedField I J j g) x
    ∀ o : Orientation ℝ (TangentSpace J q) Slot, ∀ A Z : TangentSpace J q,
      (g q u A < 0 → signedDensity L o A Z (columns J j C x) = -g q Z u * d) ∧
      (0 < g q u A → signedDensity L o A Z (columns J j C x) = g q Z u * d) := by
  intro q L d o A Z
  letI := tangent_finite J q
  let G := C.form (inducedField I J j g) x
  have ht : Submodule.span ℝ (range (columns J j C x)) = LinearMap.ker (L u) := by
    have he : columns J j C x = (column J j C x).toLinearMap ∘ basis.toBasis := by
      funext i
      simp [columns,basis,axis]
    rw [he,Set.range_comp,← Submodule.map_span,basis.toBasis.span_eq,Submodule.map_top]
    change LinearMap.range ((mfderiv I J j (C.toFun x)).toLinearMap.comp (C.paramD x).toLinearMap) = _
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr (C.paramD_surjective hx),Submodule.map_top]
    exact normal_hyperplane hd hg hi hu ho
  have hp : 0 < (Chart.gram G basis.toBasis).det :=
    gram_det_positive basis.toBasis G.toBilinForm (fun _ _ => hg.symm _ _ _)
      (fun v hv => orthogonal_positive hg hu (ho (C.paramD x v))
        ((map_ne_zero_iff _ hi).mpr ((map_ne_zero_iff _ (C.paramD_injective hx)).mpr hv)))
  have he : Chart.gram G basis.toBasis =
      Matrix.of (fun i k => L (columns J j C x i) (columns J j C x k)) := by
    ext i k
    simp only [Chart.gram_apply,Matrix.of_apply,basis,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply,columns,axis]
    rfl
  have hD : d = Real.sqrt (Matrix.of
      fun i k => L (columns J j C x i) (columns J j C x k)).det := by
    change Real.sqrt |(Chart.gram G basis.toBasis).det| = _
    rw [abs_of_pos hp,he]
  rw [hD]
  exact BoundaryAlgebra.signed_spacelike L o ((tangent_finrank q).trans hd) A Z u _
    ht hu (hg.symm _) (he ▸ hp.le)

end Curvature.Bel.Boundary
