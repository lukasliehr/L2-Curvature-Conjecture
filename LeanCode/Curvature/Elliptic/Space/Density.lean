import Curvature.Elliptic.Space.Approximation

/-! # Dense inclusion of the smooth compact tests in the elliptic space X -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Elliptic.X

open Sobolev Homogeneous

variable (𝕜 : Type*) [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem test_hessian_mem (φ : Homogeneous.Test V) : MemLp (classicalHessian φ) 2 :=
  classicalGradient_memLp ((classicalGradient_smooth φ.contDiff).of_le (by simp))
    (classicalGradient_compact φ.hasCompactSupport) _

def ofTest (φ : Homogeneous.Test V) : X 𝕜 V :=
  ⟨WithLp.toLp 1 (ι 𝕜 φ,(test_hessian_mem φ).toLp _),
    WeakGradient.congr_top (classical_weak_gradient (classicalGradient_smooth φ.contDiff))
      (testGradient_ae 𝕜 φ).symm (test_hessian_mem φ).coeFn_toLp.symm⟩

theorem ofTest_value (φ : Homogeneous.Test V) : (ofTest 𝕜 φ).value = testValue 𝕜 φ :=
  J_ι 𝕜 φ

theorem ofTest_ae (φ : Homogeneous.Test V) : ⇑(ofTest 𝕜 φ).value =ᵐ[volume] φ := by
  rw [ofTest_value]
  exact testValue_ae _ _

theorem ofTest_gradient (φ : Homogeneous.Test V) :
    ⇑(ofTest 𝕜 φ).gradient =ᵐ[volume] classicalGradient φ := testGradient_ae _ _

theorem ofTest_hessian (φ : Homogeneous.Test V) :
    ⇑(ofTest 𝕜 φ).hessian =ᵐ[volume] classicalHessian φ := (test_hessian_mem φ).coeFn_toLp

theorem valueL_apply (u : X 𝕜 V) : valueL 𝕜 V u = u.value := rfl

theorem ofTest_valueL (φ : Homogeneous.Test V) : valueL 𝕜 V (ofTest 𝕜 φ) = testValue 𝕜 φ :=
  ofTest_value 𝕜 φ

def test : Homogeneous.Test V →ₗ[𝕜] X 𝕜 V where
  toFun := ofTest 𝕜
  map_add' φ ψ := derivativeGraph_ext (map_add (ι 𝕜) φ ψ)
  map_smul' c φ := derivativeGraph_ext (map_smul (ι 𝕜) c φ)

theorem test_injective : Function.Injective (test 𝕜 (V := V)) := by
  intro φ ψ he
  apply testValue_injective 𝕜
  rw [← ofTest_value, ← ofTest_value]
  exact congrArg value he

theorem norm_test (φ : Homogeneous.Test V) :
    ‖test 𝕜 φ‖ = (eLpNorm (classicalGradient φ) 2 volume).toReal +
      (eLpNorm (classicalHessian φ) 2 volume).toReal := by
  change ‖ofTest 𝕜 φ‖ = _
  rw [norm_eq,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (ofTest_gradient _ _),
    eLpNorm_congr_ae (ofTest_hessian _ _)]

variable {𝕜}

set_option maxHeartbeats 650000 in
theorem approximate (u : X 𝕜 V) :
    ∃ φ : ℕ → Homogeneous.Test V, Tendsto (fun n ↦ test 𝕜 (φ n)) atTop (𝓝 u) := by
  obtain ⟨φ,hφ⟩ := Truncation.smooth_pair u.weak u.weak_second
    (Lp.memLp _) (Lp.memLp _) u.gradient_l6.1 (Lp.memLp _)
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hφ
  rw [ENNReal.toReal_zero] at he
  refine ⟨φ,tendsto_iff_norm_sub_tendsto_zero.mpr (he.congr ?_)⟩
  intro n
  let v := ofTest 𝕜 (φ n)
  have h₁ : ⇑(v-u).gradient =ᵐ[volume] classicalGradient (φ n) - ⇑u.gradient := by
    change ⇑(gradientL 𝕜 V (v-u)) =ᵐ[volume] _
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((ofTest_gradient 𝕜 _).sub EventuallyEq.rfl)
  have h₂ : ⇑(v-u).hessian =ᵐ[volume] classicalHessian (φ n) - ⇑u.hessian := by
    change ⇑(hessianL 𝕜 V (v-u)) =ᵐ[volume] _
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((ofTest_hessian 𝕜 _).sub EventuallyEq.rfl)
  change (eLpNorm (classicalGradient (φ n) - ⇑u.gradient) 2 volume +
    eLpNorm (classicalHessian (φ n) - ⇑u.hessian) 2 volume).toReal = ‖v-u‖
  rw [norm_eq,Lp.norm_def,Lp.norm_def,← eLpNorm_congr_ae h₁,← eLpNorm_congr_ae h₂,
    ENNReal.toReal_add (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)]

theorem approximate_joint (u : X 𝕜 V) :
    ∃ φ : ℕ → Homogeneous.Test V, Tendsto (fun n ↦ ‖test 𝕜 (φ n) - u‖ +
      ‖testValue 𝕜 (φ n) - u.value‖) atTop (𝓝 0) := by
  obtain ⟨φ,hφ⟩ := u.approximate
  have hh : Tendsto (fun n ↦ testValue 𝕜 (φ n)) atTop (𝓝 u.value) :=
    (((valueL 𝕜 V).continuous.tendsto u).comp hφ).congr fun _ ↦ ofTest_value 𝕜 _
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hφ).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hh)
  rw [zero_add] at ht
  exact ⟨φ,ht⟩

theorem test_dense : DenseRange (test 𝕜 (V := V)) := by
  intro u
  obtain ⟨φ,hφ⟩ := u.approximate
  exact mem_closure_of_tendsto hφ (Eventually.of_forall fun _ ↦ Set.mem_range_self _)

end Curvature.Elliptic.X
