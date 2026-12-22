import Curvature.Geometry.Optical

/-!
# The oriented null pair

Part (1) of `st:geometry:optical-basic`. The positivity condition on
the time derivative fixes the square root and the sign of the generator.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

theorem length (hp : p ∈ U) :
    Real.sqrt (a.metric p (f.spatialGradient p) (f.spatialGradient p)) =
      act a.T f.u p ∧ act a.T f.u p = (f.b p)⁻¹ := by
  rw [f.spatialGradient_sq hp,Real.sqrt_sq (f.positive p hp).le,b,inv_inv]
  exact ⟨rfl,rfl⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem generator (hp : p ∈ U) : f.L p = (-f.b p) • gradient A a.metric f.u p := by
  change a.T p + (-f.b p) • (gradient A a.metric f.u p + act a.T f.u p • a.T p) = _
  rw [smul_add,smul_smul,neg_mul,b,inv_mul_cancel₀ (f.positive p hp).ne',neg_one_smul]
  abel

theorem generator_T (p : I × M) : a.metric p (f.L p) (a.T p) = -1 := by
  rw [a.metric_symm]
  change a.metric p (a.T p) (a.T p + f.N p) = _
  rw [map_add,a.unit,f.orthogonal,add_zero]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem generator_null (hp : p ∈ U) : a.metric p (f.L p) (f.L p) = 0 := by
  rw [f.generator hp,map_smul (a.metric p),smul_apply,map_smul,f.null p hp,smul_zero,smul_zero]

theorem generator_opposite (hp : p ∈ U) : a.metric p (f.L p) (f.Lbar p) = -2 := by
  change a.metric p (f.L p) (a.T p - f.N p) = _
  rw [map_sub,f.generator_T]
  change -1 - a.metric p (a.T p + f.N p) (f.N p) = _
  rw [map_add,add_apply,f.orthogonal,f.unit hp]
  norm_num

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem grad_generator (hp : p ∈ U) :
    gradient A a.metric f.u p = (-(f.b p)⁻¹) • f.L p := by
  rw [f.generator hp,smul_smul,neg_mul_neg,inv_mul_cancel₀ (f.positive_b hp).ne',one_smul]

theorem du (hp : p ∈ U) (x : TangentSpace A p) :
    mvfderiv A f.u p x = -(f.b p)⁻¹ * a.metric p (f.L p) x := by
  rw [← a.smooth.gradient_pairing,f.grad_generator hp,map_smul,smul_apply,smul_eq_mul]

theorem generator_u (hp : p ∈ U) : act f.L f.u p = 0 := by
  rw [act,f.du hp,f.generator_null hp,mul_zero]

theorem screen_du (hp : p ∈ U) (x : (f.screen.fibre p).plane) :
    mvfderiv A f.u p x.val = 0 := by
  have ht : a.metric p (a.T p) x.val = 0 := x.property.1
  have hn : a.metric p (f.N p) x.val = 0 := x.property.2
  rw [f.du hp]
  change _ * a.metric p (a.T p + f.N p) x.val = 0
  rw [map_add,add_apply,ht,hn,add_zero,mul_zero]

end Curvature.Optical.Phase
