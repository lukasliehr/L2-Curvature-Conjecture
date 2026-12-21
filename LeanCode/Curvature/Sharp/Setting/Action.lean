import Curvature.Sharp.Setting.Overlap
import Curvature.Sharp.Setting.Real
import Curvature.Sobolev.Compatibility

/-!
# Injective realization of the physical sum space

The negative-order action on a scalar Schwartz test is integration
against the physical sum. Independence of the decomposition and
injectivity therefore hold on a.e. classes, including real inputs.
This is the realization of Definition 23.1 (2).
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

section Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem l1_action (f : L1Class E) (φ : 𝓢(X,ℂ)) :
    Hs.action (-2) (l1 E f) φ = ∫ x, φ x • f x := by
  rw [Hs.action_of_representative _ (frequency_l1 _)]
  have hi (ψ : 𝓢(X,ℂ)) : (∫ x, (𝓕 ψ) x • f x) = ∫ ξ, ψ ξ • 𝓕 (f : X → E) ξ := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := volume) (ν := volume) (L := innerₗ X) Real.continuous_fourierChar continuous_inner
      ψ.integrable (L1.integrable_coeFn f)
  have he := hi (𝓕⁻ φ)
  rw [fourier_fourierInv_eq] at he
  rw [he]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,SchwartzMap.fourier_coe]

theorem l2_action (g : L2Class 2 E) (φ : 𝓢(X,ℂ)) :
    Hs.action (-2) (l2 E g) φ = ∫ x, φ x • g x := by
  change Hs.action (-2) (Hs.lower (by norm_num : (-2:ℝ) ≤ 0) ((Hs.zeroEquiv 2 E).symm g)) φ = _
  rw [Hs.action_lower,Hs.action_zero,LinearIsometryEquiv.apply_symm_apply]

theorem sum_action (f : L1Class E) (g : L2Class 2 E) (φ : 𝓢(X,ℂ)) :
    Hs.action (-2) (l1 E f + l2 E g) φ = ∫ x, φ x • (f x + g x) := by
  have hf : Integrable (fun x => φ x • f x) :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).smul (φ.memLp ⊤))
  have hg : Integrable (fun x => φ x • g x) :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).smul (φ.memLp 2))
  simp_rw [smul_add]
  rw [integral_add hf hg, map_add,add_apply,l1_action,l2_action]

theorem sum_injective {f f' : L1Class E} {g g' : L2Class 2 E} :
    l1 E f + l2 E g = l1 E f' + l2 E g' ↔ ⇑f + ⇑g =ᵐ[volume] ⇑f' + ⇑g' := by
  refine ⟨fun he => ?_, independent⟩
  have hh (u : L1Class E) (v : L2Class 2 E) : LocallyIntegrable (⇑u + ⇑v) volume :=
    (L1.integrable_coeFn u).locallyIntegrable.add ((Lp.memLp v).locallyIntegrable (by norm_num))
  apply ae_eq_of_integral_contDiff_smul_eq (hh f g) (hh f' g')
  intro φ hd hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hd' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := hc'.toSchwartzMap hd'
  have hu := (sum_action f g ψ).symm.trans
    ((congrArg (fun z => Hs.action (-2) z ψ) he).trans (sum_action f' g' ψ))
  simpa [ψ] using hu

end Complex

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_sum_injective {f f' : L1Class E} {g g' : L2Class 2 E} :
    realL1 E f + realL2 E g = realL1 E f' + realL2 E g' ↔
      ⇑f + ⇑g =ᵐ[volume] ⇑f' + ⇑g' := by
  have he := sum_injective (f := embedL1 f) (g := Sobolev.embedL2 g)
    (f' := embedL1 f') (g' := Sobolev.embedL2 g')
  rw [← Subtype.val_inj]
  refine he.trans ?_
  have h (u : L1Class E) (v : L2Class 2 E) :
      ⇑(embedL1 u) + ⇑(Sobolev.embedL2 v) =ᵐ[volume] fun x => Complexified.embed ((⇑u + ⇑v) x) := by
    filter_upwards [embedL1_ae u,Sobolev.embedL2_ae v] with x hu hv
    rw [Pi.add_apply,Pi.add_apply,hu,hv,map_add]
  constructor
  · intro hm
    exact (((h f g).symm.trans hm).trans (h f' g')).mono fun _ hx => Complexified.embed.injective hx
  · intro hm
    refine (h f g).trans (EventuallyEq.trans ?_ (h f' g').symm)
    filter_upwards [hm] with x hx
    exact congrArg Complexified.embed hx

end Real

end Curvature.Sharp
