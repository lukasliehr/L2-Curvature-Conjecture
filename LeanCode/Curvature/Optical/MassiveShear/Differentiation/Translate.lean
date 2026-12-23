import Curvature.Sharp.Setting.Basic
import Curvature.Sobolev.Embedding
import Curvature.Sobolev.IntegralPlancherel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Translations of square integrable classes

For `st:a19-massive-shear:differentiation`. The derivative of a curve of classes agrees almost
everywhere with the derivative of any family of representatives, since the difference quotients
converge almost everywhere along a sequence. On the Fourier side a translation is a multiplication
by a character.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology SchwartzMap
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class kernel)

/-- The derivative of a curve of classes is the derivative of its representatives. -/
theorem ae_derivative {α E : Type} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ → Lp E 2 μ} {c' : Lp E 2 μ} (hc : HasDerivAt c c' 0)
    {φ : ℝ → α → E} {φ' : α → E} (he : ∀ᶠ s in 𝓝 0, ⇑(c s) =ᵐ[μ] φ s)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun s => φ s x) (φ' x) 0) : ⇑c' =ᵐ[μ] φ' := by
  obtain ⟨u,hu⟩ := exists_seq_tendsto (𝓝[≠] (0:ℝ))
  have h₀ := he.self_of_nhds
  have h₁ := (hasDerivAt_iff_tendsto_slope_zero.mp hc).comp hu
  obtain ⟨ns,hn,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hu.mono_right nhdsWithin_le_nhds).eventually he)
  have h₃ : ∀ᵐ x ∂μ, ∀ n, N ≤ n → ((u n)⁻¹ • (c (0 + u n) - c 0) : Lp E 2 μ) x =
      (u n)⁻¹ • (φ (0 + u n) x - φ 0 x) := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : N ≤ n
    · filter_upwards [Lp.coeFn_smul (u n)⁻¹ (c (0 + u n) - c 0),Lp.coeFn_sub (c (0 + u n)) (c 0),
        h₀,hN n hn] with x h₁ h₂ h₃ h₄ _
      rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,zero_add,h₄]
    · exact .of_forall fun x h => absurd h hn
  filter_upwards [h₂,h₃,hd] with x h₂ h₃ hd
  refine tendsto_nhds_unique h₂ (((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp
    (hu.comp hn.tendsto_atTop)).congr' ?_)
  filter_upwards [eventually_ge_atTop N] with n hN
  exact (h₃ (ns n) (hN.trans (hn.id_le n))).symm

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The translated class `y ↦ g(y+a)`. -/
def translate (a : X) : L2Class 2 W →ₗᵢ[ℂ] L2Class 2 W :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume a)

theorem translate_ae (a : X) (g : L2Class 2 W) :
    ⇑(translate a g) =ᵐ[volume] fun y => g (y+a) := Lp.coeFn_compMeasurePreserving _ _

/-- A representative of a class is translated with it. -/
theorem translate_of {g : L2Class 2 W} {f : X → W} (h : ⇑g =ᵐ[volume] f) (a : X) :
    ⇑(translate a g) =ᵐ[volume] fun y => f (y+a) :=
  (translate_ae a g).trans
    ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp h)

theorem translate_add (a b : X) (g : L2Class 2 W) :
    translate a (translate b g) = translate (b+a) g := by
  refine Lp.ext ((translate_of (translate_ae b g) a).trans (EventuallyEq.symm ?_))
  refine (translate_ae (b+a) g).trans (.of_forall fun y => ?_)
  dsimp only
  rw [add_comm b a,add_assoc]

theorem translate_zero (g : L2Class 2 W) : translate 0 g = g :=
  Lp.ext ((translate_ae 0 g).trans (.of_forall fun y => by simp only [add_zero]))

variable [CompleteSpace W]

/-- Translation is multiplication by a character on the Fourier side. -/
theorem fourier_translate (a : X) (g : L2Class 2 W) :
    (𝓕 (translate a g) : L2Class 2 W) =ᵐ[volume] fun ξ =>
      kernel (2 * π) a ξ • (𝓕 g : L2Class 2 W) ξ := by
  have hc : Continuous (kernel (2 * π) a) := by unfold kernel; fun_prop
  have hm := memLp_top_of_bound (μ := volume) hc.aestronglyMeasurable 1
    (.of_forall fun ξ => (Sobolev.norm_kernel _ _ ξ).le)
  let M := (ContinuousLinearMap.lsmul ℂ (E := W) ℂ).holderL volume ⊤ 2 2 (hm.toLp _)
  have hM (f : L2Class 2 W) : (M f : X → W) =ᵐ[volume] fun ξ => kernel (2 * π) a ξ • f ξ := by
    have h := (ContinuousLinearMap.lsmul ℂ (E := W) ℂ).coeFn_holder (r := 2) (hm.toLp _) f
    filter_upwards [h,hm.coeFn_toLp] with ξ hξ hξ'
    exact hξ.trans (by rw [hξ',ContinuousLinearMap.lsmul_apply])
  let U := (Lp.fourierTransformₗᵢ X W).toContinuousLinearEquiv.toContinuousLinearMap
  have he : U ∘L (translate a).toContinuousLinearMap = M ∘L U := by
    apply Sobolev.fourier_extension_unique
    intro φ
    let f := φ.toLp 2 volume
    have hi : Integrable (f : X → W) := φ.integrable.congr (φ.coeFn_toLp 2).symm
    have hT : (translate a f : X → W) =ᵐ[volume] ((f : X → W) ∘ (· + a)) :=
      Lp.coeFn_compMeasurePreserving _ _
    have hi' := (hi.comp_add_right a).congr hT.symm
    apply Lp.ext
    apply (Sobolev.fourier_class_eq_ae (translate a f) hi').trans
    apply EventuallyEq.trans _ (hM (𝓕 f)).symm
    filter_upwards [Sobolev.fourier_class_eq_ae f hi] with ξ hξ
    rw [hξ,Real.fourier_congr_ae hT]
    have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      volume (innerₗ X) (f : X → W) a) ξ
    simpa only [Circle.smul_def,Real.fourierChar_apply] using! h
  have hu : 𝓕 (translate a g) = M (𝓕 g) := DFunLike.congr_fun he g
  exact hu.symm ▸ hM (𝓕 g)

end Curvature.Optical.MassiveShear.Differentiation
