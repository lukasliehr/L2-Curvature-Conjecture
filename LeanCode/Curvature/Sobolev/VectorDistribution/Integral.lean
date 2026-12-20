import Curvature.Sobolev.VectorDistribution.Local

/-!
# Distributional injection of locally integrable classes

Evaluation at a test is continuous for the L¹ seminorm of any compact
containing its closed support. Separation uses the embedded real tests.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Sobolev.VectorDistribution

variable {d : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]

namespace L1Loc

omit [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] in
theorem test_integrable (u : L1Loc d 𝕜 E) (φ : Test d 𝕜) :
    Integrable fun x ↦ φ x • u.repr x :=
  u.locallyIntegrable.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport

omit [SMulCommClass ℝ 𝕜 E] in
theorem integral_bound (u : L1Loc d 𝕜 E) (K : CompactSet d) (φ : Test d 𝕜)
    (hs : tsupport φ ⊆ K.val) :
    ‖∫ x, φ x • u.repr x‖ ≤ ‖restrictions u K‖ * testSup φ := by
  have he : ∀ x ∉ K.val, φ x • u.repr x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he,restrict_norm, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono ((u.test_integrable φ).integrableOn.norm)
    ((u.locallyIntegrable.integrableOn_isCompact K.property).norm.mul_const _) ?_
  intro x
  dsimp only
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_testSup _ _) (norm_nonneg _)

theorem integral_distribution (u : L1Loc d 𝕜 E) :
    IsDistribution (fun φ : Test d 𝕜 ↦ ∫ x, φ x • u.repr x) := by
  refine ⟨fun φ ψ ↦ ?_,fun c φ ↦ ?_,fun K hk ↦ ?_⟩
  · simp only [FunLike.coe_add,Pi.add_apply,add_smul]
    exact integral_add (u.test_integrable φ) (u.test_integrable ψ)
  · simp only [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,mul_smul,integral_smul]
  · refine ⟨‖restrictions u ⟨K,hk⟩‖,norm_nonneg _,0,fun φ hs ↦ ?_⟩
    exact (u.integral_bound ⟨K,hk⟩ φ hs).trans
      (mul_le_mul_of_nonneg_left (testSup_le φ 0) (norm_nonneg _))

def integrate : L1Loc d 𝕜 E →ₗ[𝕜] Space d 𝕜 E where
  toFun u := ⟨_,u.integral_distribution⟩
  map_add' u v := by
    refine Subtype.ext (funext fun φ ↦ ?_)
    change (∫ x, φ x • (u+v).repr x) = (∫ x, φ x • u.repr x) + ∫ x, φ x • v.repr x
    rw [← integral_add (u.test_integrable φ) (v.test_integrable φ)]
    apply integral_congr_ae
    filter_upwards [repr_add u v] with x hx using by rw [hx,Pi.add_apply,smul_add]
  map_smul' c u := by
    refine Subtype.ext (funext fun φ ↦ ?_)
    change (∫ x, φ x • (c • u).repr x) = c • ∫ x, φ x • u.repr x
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [repr_smul c u] with x hx using by rw [hx,Pi.smul_apply,smul_comm c]

theorem integrate_apply (u : L1Loc d 𝕜 E) (φ : Test d 𝕜) :
    (integrate u).val φ = ∫ x, φ x • u.repr x := rfl

theorem continuous_integrate : Continuous (integrate (d := d) (𝕜 := 𝕜) (E := E)) := by
  apply VectorDistribution.continuous_iff.mpr
  intro φ
  rw [continuous_iff_continuousAt]
  intro u
  let K : CompactSet d := ⟨tsupport φ,φ.hasCompactSupport⟩
  have hh : Continuous fun v : L1Loc d 𝕜 E ↦ restrictions (v-u) K :=
    (continuous_apply K).comp (inducing.continuous.comp (continuous_id.sub continuous_const))
  have ht := ((hh.norm.tendsto u).mul_const (testSup φ))
  simp only [sub_self,map_zero,Pi.zero_apply,norm_zero,zero_mul] at ht
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ norm_nonneg _) fun v ↦ ?_
  have h : ‖(integrate (v-u)).val φ‖ ≤ ‖restrictions (v-u) K‖ * testSup φ :=
    integral_bound _ K φ Subset.rfl
  rw [map_sub] at h
  exact h

def injection : L1Loc d 𝕜 E →L[𝕜] Space d 𝕜 E :=
  ⟨integrate,continuous_integrate⟩

theorem injection_apply (u : L1Loc d 𝕜 E) (φ : Test d 𝕜) :
    (injection u).val φ = ∫ x, φ x • u.repr x := rfl

theorem injection_ofFunction (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    {f : Domain d → E} (hf : LocallyIntegrable f) (φ : Test d 𝕜) :
    (injection (ofFunction 𝕜 hf)).val φ = ∫ x, φ x • f x := by
  rw [injection_apply]
  apply integral_congr_ae
  filter_upwards [repr_ofFunction 𝕜 hf] with x hx using by rw [hx]

theorem injection_injective [CompleteSpace E] [IsScalarTower ℝ 𝕜 E] :
    Function.Injective (injection (d := d) (𝕜 := 𝕜) (E := E)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hz : u.repr =ᵐ[volume] 0 := by
    have hh := test_separation (Ω := ⊤) (u.locallyIntegrable.locallyIntegrableOn _) (by
      intro φ
      rw [test_integral_eq]
      have h := injection_apply u (TestFunction.postcompCLM RCLike.ofRealCLM φ)
      rw [hu] at h
      simpa only [TestFunction.postcompCLM_apply, Function.comp_apply,
        RCLike.ofRealCLM_apply, ← RCLike.real_smul_eq_coe_smul] using! h.symm)
    simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hh
  exact ext (hz.trans repr_zero.symm)

end L1Loc
end Curvature.Sobolev.VectorDistribution
