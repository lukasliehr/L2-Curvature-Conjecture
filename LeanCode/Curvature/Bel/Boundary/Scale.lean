import Curvature.Bel.Boundary.Measure

/-!
# Rescaling the null generator

In part (b) of `st:bel:boundary` the chosen transverse representative
scales by the reciprocal of the positive function. Uniqueness of the
measure with the given chart integrals globalizes this identity.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary.Surface

open BoundaryAlgebra
variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W V : Along J j}
    (h : Surface I J g j W) (hv : Normalized g W V)
    {c : M → ℝ} (hc : Continuous c) (hp : ∀ p, 0 < c p)

include h hc hp

theorem scaled : Surface I J g j (fun p => c p • W p) := by
  refine ⟨h.dim,h.lorentz,h.smooth,h.immersion,?_,?_⟩
  · intro p
    rw [h.tangent]
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker,map_smul,LinearMap.smul_apply,smul_eq_mul,
      mul_eq_zero,or_iff_right (hp p).ne']
  · intro a
    simp only [map_smul]
    exact hc.continuousOn.smul (h.continuous a)

omit h [FiniteDimensional ℝ F] [IsManifold J 1 N] in
include hv in
theorem scaled_normalized : Normalized g (fun p => c p • W p) (fun p => (c p)⁻¹ • V p) := by
  refine ⟨fun a => ?_,fun p => ?_⟩
  · simp only [map_smul]
    exact (hc.inv₀ (fun p => (hp p).ne')).continuousOn.smul (hv.continuous a)
  · rw [map_smul (g (j p)),smul_apply,map_smul,smul_smul,mul_inv_cancel₀ (hp p).ne',one_smul,hv.pairing]

include hv

theorem density_scaled (C : MetricCoordinates I M) (x : E) :
    (h.scaled hc hp).density C (fun p => (c p)⁻¹ • V p) x =
      (c (C.toFun x))⁻¹ * h.density C V x := by
  letI := tangent_finite J (j (C.toFun x))
  exact (normalized_rescale (h.lorentz.toSmoothMetric.flat _) (h.dimension _) (W (C.toFun x)) _
    (columns J j C x) (hp _) (hv.pairing _)).2

variable [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem measure_scaled :
    (h.scaled hc hp).measure (scaled_normalized hv hc hp) =
      (h.measure hv).withDensity (fun p => ENNReal.ofReal (c p)⁻¹) := by
  symm
  apply (h.scaled hc hp).eq_measure_of_lintegral (scaled_normalized hv hc hp)
  intro C f hf
  have hm : Measurable (fun p => ENNReal.ofReal (c p)⁻¹) := (hc.inv₀ fun p => (hp p).ne').measurable.ennreal_ofReal
  erw [restrict_withDensity C.target_open.measurableSet,
    lintegral_withDensity_eq_lintegral_mul _ hm hf,h.lintegral_patch hv C (hm.mul hf)]
  refine setLIntegral_congr_fun C.source_measurable fun x _ => ?_
  simp only [Pi.mul_apply,h.density_scaled hv hc hp,ENNReal.ofReal_mul (inv_pos.mpr (hp _)).le]
  ring

end Curvature.Bel.Boundary.Surface
