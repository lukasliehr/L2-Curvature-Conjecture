import Curvature.Geometry.ConnectionScaling
import Curvature.Geometry.NormScaling
import Curvature.Harmonic.TensorNorm

/-!
# Scalar curvature and the squared tensor norm under rescaling

Part 3, `st:harmonic-b:notation` (6). Trace the unchanged Ricci tensor
in the basis obtained by multiplying each orthonormal vector by the
length scale. The full contraction uses that same metric rescaling.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.LimitNotation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {g : BilinearField I M}
    (hg : IsRiemannian I g) {r : ℝ} (hr : 0 < r)

theorem rescaled_metric (hg : IsRiemannian I g) (hr : 0 < r) :
    IsRiemannian I ((r ^ 2)⁻¹ • g) :=
  ⟨hg.scale (by positivity), fun p v hv => mul_pos (by positivity) (hg.positive p v hv)⟩

variable [IsManifold I 1 M]

theorem rescaled_scalar (p : M) :
    (rescaled_metric hg hr).scalar p = r ^ 2 * hg.scalar p := by
  obtain ⟨b,hb⟩ := hg.exists_ortho p
  let c := b.unitsSMul (fun _ => Units.mk0 r hr.ne')
  have he (i) : c i = r • b i := by
    rw [show c = _ from rfl, Basis.unitsSMul_apply]
    rfl
  have hc (i j) : ((r^2)⁻¹ • g) p (c i) (c j) = if i = j then 1 else 0 := by
    change (r ^ 2)⁻¹ * g p (c i) (c j) = _
    have hb' : g p (b i) (b j) = if i = j then 1 else 0 := hb i j
    rw [he, he, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, hb']
    field_simp
  have h₁ := (hg.signed_traces (ε := fun _ => 1) (b := b) (by simp) hb).2
  have h₂ := ((rescaled_metric hg hr).signed_traces
    (ε := fun _ => 1) (b := c) (by simp) hc).2
  have hR : (rescaled_metric hg hr).ricciJet 0 = hg.ricciJet 0 :=
    (hg.connection_scaling (by positivity : 0 < (r ^ 2)⁻¹)).2.2.2.2
  rw [h₂,h₁,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [one_mul,SmoothMetric.ricciValue,hR,he]
  have hv : ![r • b i, r • b i] = fun j : Fin 2 => r • (![b i, b i] j) := by
    funext j
    fin_cases j <;> rfl
  rw [hv,ContinuousMultilinearMap.map_smul_univ]
  simp

/-- All covariant ranks use one factor of the length scale per slot. -/
theorem rescaled_tensorNorm {p : M} {d : ℕ} (T : Tensor (TangentSpace I p) 0 d)
    {a : ℝ} (ha : 0 ≤ a) :
    (rescaled_metric hg hr).tensorNorm (a • T) = a * r ^ d * hg.tensorNorm T := by
  letI := tangent_finite I p
  exact Tensor.metricNorm_scale (L := hg.flat p) (L' := (rescaled_metric hg hr).flat p)
    hr ha (fun _ _ => rfl) T

theorem rescaled_second_norm {p : M} (k : Tensor (TangentSpace I p) 0 2) :
    (rescaled_metric hg hr).tensorNorm (r⁻¹ • k) ^ 2 = r ^ 2 * hg.tensorNorm k ^ 2 := by
  rw [rescaled_tensorNorm hg hr k (inv_nonneg.mpr hr.le),
    show r⁻¹ * r ^ 2 = r by field_simp, mul_pow]

theorem rescaled_constraint {p : M} {k : Tensor (TangentSpace I p) 0 2}
    (hk : hg.scalar p = hg.tensorNorm k ^ 2) :
    (rescaled_metric hg hr).scalar p = (rescaled_metric hg hr).tensorNorm (r⁻¹ • k) ^ 2 := by
  rw [rescaled_scalar hg hr, rescaled_second_norm hg hr, hk]

end Curvature.Harmonic.LimitNotation
