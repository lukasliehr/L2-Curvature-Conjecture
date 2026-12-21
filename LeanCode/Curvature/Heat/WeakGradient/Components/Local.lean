import Curvature.Heat.WeakGradient.Components.Rows
import Curvature.Sobolev.WeakDerivative

/-!
# Localizing a component on a compact set

For `st:heat-a:form-domain`(5), any smooth local section agrees near
a prescribed compact set with a single compact smooth global section.
The scalar distributional equation passes to the local representative.
-/

open Filter MeasureTheory Set TopologicalSpace Bundle
open scoped ENNReal Bundle ContDiff Topology InnerProductSpace Distributions Manifold
noncomputable section

namespace Curvature.Heat.Plane

open Sobolev (axis HasWeakDeriv testD)

theorem BundleData.local_test (B : BundleData) {U K : Set X} {s : B.Section}
    (ho : IsOpen U) (hs : B.SmoothOn s U) (hK : IsCompact K) (hk : K ⊆ U) :
    ∃ t : B.tests, ∀ x ∈ K, t.val x = s x ∧ B.cov t.val x = B.cov s x := by
  obtain ⟨χ,hχ,_,hc,hT,⟨W,hw,hkw,hw'⟩,_⟩ := euclidean_cutoff hK ho hk
  have hm : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ χ := contMDiff_iff_contDiff.mpr hχ
  have ht : B.weight χ s ∈ B.tests := by
    constructor
    · rw [BundleData.SmoothOn,B.re_weight,B.im_weight]
      exact ⟨(hm.contMDiffOn.smul_section_of_tsupport ho hT hs.1).contMDiffOn,
        (hm.contMDiffOn.smul_section_of_tsupport ho hT hs.2).contMDiffOn⟩
    · exact ⟨tsupport χ,hc,fun x hx => by
        simp [BundleData.weight,image_eq_zero_of_notMem_tsupport hx]⟩
  refine ⟨⟨_,ht⟩,fun x hx => ?_⟩
  have he : ∀ᶠ y in 𝓝 x, B.weight χ s y = s y := by
    filter_upwards [hw.mem_nhds (hkw hx)] with y hy
    simp [BundleData.weight,hw' y hy]
  exact ⟨he.self_of_nhds,funext fun i => B.along_congr ho (hk hx)
    ⟨ht.1.1.mono (subset_univ _),ht.1.2.mono (subset_univ _)⟩ hs he (axis i)⟩

/-- Local L² and the distributional identity from matching global pairs. -/
theorem local_weak {U : Opens X} {f g : X → ℂ} {v : X}
    (h : ∀ K ⊆ (U : Set X), IsCompact K →
      ∃ u w : X → ℂ, MemLp u 2 volume ∧ MemLp w 2 volume ∧
        HasWeakDeriv volume ⊤ [v] u w ∧ EqOn u f K ∧ EqOn w g K) :
    HasWeakDeriv volume U [v] f g ∧
      ∀ K ⊆ (U : Set X), IsCompact K →
        MemLp f 2 (volume.restrict K) ∧ MemLp g 2 (volume.restrict K) := by
  have hl (K : Set X) (hk : K ⊆ U) (hK : IsCompact K) :
      MemLp f 2 (volume.restrict K) ∧ MemLp g 2 (volume.restrict K) := by
    obtain ⟨u,w,hu,hw,_,hf,hg⟩ := h K hk hK
    exact ⟨(hu.restrict K).ae_eq (hf.eventuallyEq_of_mem (ae_restrict_mem hK.measurableSet)),
      (hw.restrict K).ae_eq (hg.eventuallyEq_of_mem (ae_restrict_mem hK.measurableSet))⟩
  refine ⟨⟨?_,?_,?_⟩,hl⟩
  · apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hk hK
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hl K hk hK).1.integrable (by norm_num)
  · apply (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr
    intro K hk hK
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hl K hk hK).2.integrable (by norm_num)
  · intro φ
    obtain ⟨u,w,_,_,he,hf,hg⟩ := h (tsupport φ) φ.tsupport_subset φ.hasCompactSupport
    let ψ : 𝓓((⊤ : Opens X),ℝ) := ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩
    have H := he.equation ψ
    simp only [Sobolev.testD_cons,Sobolev.testD_nil] at H ⊢
    refine Eq.trans (integral_congr_ae ?_) (H.trans (congrArg _ (integral_congr_ae ?_)))
    · filter_upwards with x
      by_cases hx : x ∈ tsupport φ
      · rw [hg hx]; rfl
      · change φ x • g x = φ x • w x
        rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]
    · filter_upwards with x
      by_cases hx : x ∈ tsupport φ
      · rw [hf hx]; rfl
      · change fderiv ℝ φ x v • u x = fderiv ℝ φ x v • f x
        rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply,zero_smul,zero_smul]

end Curvature.Heat.Plane
