import Curvature.Tensor.Derivative.Inverse
import Curvature.Tensor.Vector

/-!
# Covariant derivatives on smooth tensor fields

Part 2, Definition 10.22 and Lemma 10.23. The two lower slots of the scalar
Hessian are evaluated in the order of the iterated derivative. We prove
symmetry directly using torsion and the bracket action on functions.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {p : M} {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι] {r s : ℕ}
    {U : Set M} {F : Field E M r s} {X Y : TangentField E M} {b : Basis ι ℝ E}
    {f : M → ℝ}

local notation "I₀" => 𝓘(ℝ, E)

theorem covAlong_const_smul (hg : SmoothMetric I₀ g) (X : TangentField E M)
    (hU : IsOpen U) (hu : p ∈ U) (hF : RegularOn b ∞ F U) (a : ℝ) :
    covAlong b hg X (a • F) p = a • covAlong b hg X F p := by
  have h := covAlong_leibniz hg X (f := fun _ => a) hU hu hF contMDiffOn_const
  have he : Curvature.act X (fun _ => a) p = 0 := by
    simp [Curvature.act, mvfderiv, mfderiv_const]
  rw [he, zero_smul, zero_add] at h
  exact h

def hessian (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g) (f : M → ℝ) :
    Field E M 0 2 :=
  covariantDerivative b hg (covariantDerivative b hg (scalar E f))

theorem hessian_apply (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g)
    (hU : IsOpen U) (hu : p ∈ U) (hf : ContMDiffOn I₀ 𝓘(ℝ, ℝ) ∞ f U)
    (X : TangentField E M) (hY : SmoothOn Y U) :
    scalarEquiv _ (insert 0 (Y p) (insert 0 (X p) (hessian b hg f p))) =
      Curvature.act X (Curvature.act Y f) p - Curvature.act (hg.cov X Y) f p := by
  have hs := smooth_scalar b hU hf
  rw [hessian, covariantDerivative_twice hg hU hu hs X hY, map_sub,
    covAlong_scalar_value hg X hU hu (smooth_covAlong hg hU hY hs),
    covAlong_scalar hg b _ hU hu hf]
  have e : (fun q => scalarEquiv _ (covAlong b hg Y (scalar E f) q)) =ᶠ[𝓝 p]
      Curvature.act Y f := by
    filter_upwards [hU.mem_nhds hu] with q hq
    rw [covAlong_scalar hg b Y hU hq hf, scalar, LinearEquiv.apply_symm_apply]
  have d := e.mfderiv_eq (I := I₀) (I' := 𝓘(ℝ, ℝ))
  have hd := DFunLike.congr_fun d (X p)
  rw [scalar, LinearEquiv.apply_symm_apply]
  exact congrArg (· - Curvature.act (hg.cov X Y) f p) hd

theorem hessian_symm (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g)
    (hU : IsOpen U) (hu : p ∈ U) (hf : ContMDiffOn I₀ 𝓘(ℝ, ℝ) ∞ f U)
    (hX : SmoothOn X U) (hY : SmoothOn Y U) :
    insert 0 (Y p) (insert 0 (X p) (hessian b hg f p)) =
      insert 0 (X p) (insert 0 (Y p) (hessian b hg f p)) := by
  apply (scalarEquiv _).injective
  rw [hessian_apply b hg hU hu hf X hY, hessian_apply b hg hU hu hf Y hX]
  have dx := (hX.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt (by simp)
  have dy := (hY.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt (by simp)
  have h := bracket_action hU hu (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) dx dy
  rw [← hg.cov_torsion dx dy, map_sub] at h
  change Curvature.act (hg.cov X Y) f p - Curvature.act (hg.cov Y X) f p =
    Curvature.act X (Curvature.act Y f) p - Curvature.act Y (Curvature.act X f) p at h
  linarith

end Curvature.Tensor
