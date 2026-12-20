import Curvature.Sobolev.Homogeneous.Core

/-!
# Canonical L⁶ representatives in the homogeneous completion

Part (b) of `sc:fourier:homogeneous-completion`. The unique continuous
linear extension has the same Sobolev bound. Local L² closedness identifies
the L² tuple in the completion with the weak gradient of that representative.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Distributions ContDiff Topology

namespace Curvature.Sobolev.Homogeneous

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]

theorem local_of_six {u : ℕ → L6 E} {f : L6 E} (h : Tendsto u atTop (𝓝 f)) :
    TendstoLocalL2 ⊤ (fun n ↦ ⇑(u n)) atTop ⇑f := by
  intro K _ hk
  let μ := (volume : Measure (Domain 3)).restrict K
  have hm : μ univ < ⊤ := by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top
  haveI : IsFiniteMeasure μ := ⟨hm⟩
  have h₂ : (2 : ℝ≥0∞) ≤ 6 := by norm_num
  have he := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h
  let r := 1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal
  have ht := ENNReal.Tendsto.mul_const (b := μ univ ^ r) he
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by unfold r; norm_num) hm.ne))
  rw [zero_mul] at ht
  refine ⟨((Lp.memLp f).restrict K).mono_exponent h₂,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) ?_⟩
  intro n
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h₂
    (((Lp.memLp (u n)).sub (Lp.memLp f)).restrict K).1).trans
    (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

theorem local_of_gradient {u : ℕ → Gradients E} {g : Gradients E}
    (h : Tendsto u atTop (𝓝 g)) (j : Fin 3) :
    TendstoLocalL2 ⊤ (fun n x ↦ u n x j) atTop (fun x ↦ g x j) := by
  have he := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h
  apply TendstoLocalL2.of_global ((Lp.memLp g).eval_piLp j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ ↦ zero_le) fun n ↦ eLpNorm_mono fun x ↦ PiLp.norm_apply_le ((⇑(u n) - ⇑g) x) j

variable [InnerProductSpace ℝ E] [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (𝕜)

theorem test_weak (φ : Test E) : HasWeakGradient ⊤ (testValue 𝕜 φ) (testGradient 𝕜 φ) := by
  refine ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun j ↦ ?_⟩
  refine (hasWeakDeriv_of_contDiffOn (φ.contDiff.of_le (by simp)).contDiffOn (axis j)).congr
    (ae_restrict_of_ae (testValue_ae 𝕜 φ).symm) (ae_restrict_of_ae ?_)
  filter_upwards [testGradient_ae 𝕜 φ] with x hx
  rw [hx]
  rfl

variable [CompleteSpace E]

def J : Space 𝕜 E →L[𝕜] L6 E := (testValue 𝕜).extendOfNorm (ι 𝕜)

theorem J_ι (φ : Test E) : J 𝕜 (ι 𝕜 φ) = testValue 𝕜 φ :=
  LinearMap.extendOfNorm_eq (ι_dense 𝕜) ⟨S₃,test_bound 𝕜⟩ φ

theorem J_unique (T : Space 𝕜 E →L[𝕜] L6 E) (hT : ∀ φ : Test E, T (ι 𝕜 φ) = testValue 𝕜 φ) :
    T = J 𝕜 :=
  (LinearMap.extendOfNorm_unique (f := testValue 𝕜) (ι_dense 𝕜) S₃ (test_bound 𝕜) T
    (LinearMap.ext hT)).symm

theorem J_bound (x : Space 𝕜 E) : ‖J 𝕜 x‖ ≤ S₃ * ‖x‖ :=
  LinearMap.norm_extendOfNorm_apply_le (ι_dense 𝕜) S₃ (test_bound 𝕜) x

theorem J_weak (x : Space 𝕜 E) : HasWeakGradient ⊤ (J 𝕜 x) x.val := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (ι_dense 𝕜 x)
  have hF := local_of_six (((J 𝕜).continuous.tendsto x).comp ht)
  have hG := local_of_gradient (tendsto_subtype_rng.mp ht)
  refine ⟨hF.locallyIntegrable, fun j ↦ ?_⟩
  refine HasWeakDeriv.closed ?_ hF (hG j)
  intro n
  obtain ⟨φ,hφ⟩ := hu n
  dsimp only [Function.comp_apply]
  rw [← hφ, J_ι]
  exact (test_weak 𝕜 φ).2 j

theorem J_injective : Function.Injective (J 𝕜 (E := E)) := by
  intro x y he
  have hx := J_weak 𝕜 x
  rw [he] at hx
  apply Subtype.ext
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    hx.unique (J_weak 𝕜 y)

theorem J_gradient_norm (x : Space 𝕜 E) (g : Gradients E)
    (hg : HasWeakGradient ⊤ (J 𝕜 x) g) : ‖g‖ = ‖x‖ := by
  have he : g = x.val := Lp.ext (by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hg.unique (J_weak 𝕜 x))
  rw [he]
  rfl

end Curvature.Sobolev.Homogeneous
