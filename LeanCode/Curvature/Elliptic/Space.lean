import Curvature.Elliptic.Space.Representative
import Curvature.Sobolev.Embedding

/-!
# The complete elliptic space X

Proposition 7.11 (`sc:elliptic:X`). The canonical inclusion of test
functions has dense range in the exact sum norm. Its completion is
isometric to X. The other conclusions use one C₀ representative of
the original L⁶ class.
-/

noncomputable section

open MeasureTheory Metric Set Filter UniformSpace
open scoped ENNReal Real Topology ContDiff

namespace Curvature.Elliptic.X

open Sobolev Homogeneous

private theorem completion_of_dense {𝕜 A B : Type*} [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]
    (e : A →ₗᵢ[𝕜] B) (hd : DenseRange e) :
    ∃ T : Completion A ≃ₗᵢ[𝕜] B, ∀ x : A, T x = e x := by
  let i : A →ₗᵢ[𝕜] Completion A := Completion.toComplₗᵢ
  let L := e.toContinuousLinearMap.extend i.toContinuousLinearMap
  have he (x : A) : L x = e x :=
    e.toContinuousLinearMap.extend_eq (e := i.toContinuousLinearMap)
      Completion.denseRange_coe i.isometry.isUniformInducing x
  have hn (x : Completion A) : ‖L x‖ = ‖x‖ := by
    refine Completion.induction_on x (isClosed_eq L.continuous.norm continuous_norm) ?_
    intro y
    rw [he,e.norm_map]
    exact (i.norm_map y).symm
  let J : Completion A →ₗᵢ[𝕜] B := ⟨L.toLinearMap,hn⟩
  have hs : Function.Surjective J := by
    intro y
    exact closure_minimal (show range e ⊆ range J from by
      rintro _ ⟨x,rfl⟩
      exact ⟨x,he x⟩) J.isometry.isClosedEmbedding.isClosed_range (hd y)
  exact ⟨LinearIsometryEquiv.ofSurjective J hs,he⟩

variable (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional ℝ V]

theorem complete : CompleteSpace (X 𝕜 V) := inferInstance

/-- The core is the linear image of actual compact tests, carrying its
inherited X norm. The map identifying tests with this image is bijective. -/
abbrev Core := ↥(LinearMap.range (test 𝕜 (V := V)))

def coreEquiv : Homogeneous.Test V ≃ₗ[𝕜] Core 𝕜 V :=
  LinearEquiv.ofInjective _ (test_injective 𝕜)

/-- The canonical extension of a linear map to the completion of its
range with the induced norm, together with the identity on the core. -/
def IsCompletion {𝕜 A B : Type*} [RCLike 𝕜] [AddCommGroup A] [Module 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] (T : A →ₗ[𝕜] B) : Prop :=
  ∃ e : Completion (LinearMap.range T) ≃ₗᵢ[𝕜] B, ∀ x : A, e (T.rangeRestrict x) = T x

private theorem completion_of_range {𝕜 A B : Type*} [RCLike 𝕜] [AddCommGroup A] [Module 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B] (T : A →ₗ[𝕜] B)
    (ht : DenseRange T) : IsCompletion T := by
  let e := (LinearMap.range T).subtypeₗᵢ
  have hd : DenseRange e := by
    intro x
    exact closure_mono (show range T ⊆ range e from by
      rintro _ ⟨a,rfl⟩
      exact ⟨T.rangeRestrict a,rfl⟩) (ht x)
  obtain ⟨U,hU⟩ := completion_of_dense e hd
  exact ⟨U,fun a ↦ hU (T.rangeRestrict a)⟩

theorem completion :
    @IsCompletion 𝕜 (Homogeneous.Test V) (X 𝕜 V) _ _ _ _
      (inferInstance : NormedSpace 𝕜 (X 𝕜 V)) (test 𝕜 (V := V)) :=
  @completion_of_range 𝕜 (Homogeneous.Test V) (X 𝕜 V) _ _ _ _
    (inferInstance : NormedSpace 𝕜 (X 𝕜 V)) _ (test 𝕜 (V := V)) test_dense

variable {𝕜 V}

theorem unique_continuous (u : X 𝕜 V) :
    ∃! v : Field V, Continuous v ∧ Tendsto v (cocompact Point) (𝓝 0) ∧ v =ᵐ[volume] ⇑u.value :=
  ⟨u.representative,⟨u.continuous_representative,u.representative_decay,u.representative_ae⟩,
    fun _ h ↦ u.representative_unique h.1 h.2.2⟩

theorem essential_sup (u : X 𝕜 V) :
    eLpNorm (⇑u.value) ⊤ volume = ⨆ x, ‖u.representative x‖ₑ :=
  (eLpNorm_congr_ae u.representative_ae.symm).trans
    (continuous_sup_eq_eLpNorm u.continuous_representative).symm

theorem sup_rpow (u : X 𝕜 V) :
    (⨆ x, ‖u.representative x‖) ≤ C_X * ‖u.gradient‖ ^ (1 / 2 : ℝ) *
      ‖u.hessian‖ ^ (1 / 2 : ℝ) := by
  simpa only [Real.sqrt_eq_rpow] using u.sup_bound.1

theorem norm_representative_le (u : X 𝕜 V) (x : Point) :
    ‖u.representative x‖ ≤ C_X * ‖u‖ :=
  ((representativeL 𝕜 V u).toBCF.norm_coe_le_norm x).trans
    (by rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact LinearMap.norm_extendOfNorm_apply_le (f := testContinuous 𝕜 (V := V))
          (e := test 𝕜 (V := V)) test_dense C_X (test_linear 𝕜) u)

theorem convergence {u : X 𝕜 V} {v : ℕ → X 𝕜 V}
    (h : Tendsto (fun n ↦ ‖v n - u‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (v n).value) atTop (𝓝 u.value) ∧
    TendstoUniformly (fun n ↦ (v n).representative) u.representative atTop :=
  ⟨tendsto_value (tendsto_iff_norm_sub_tendsto_zero.mpr h),
    tendsto_representative (tendsto_iff_norm_sub_tendsto_zero.mpr h)⟩

end Curvature.Elliptic.X
