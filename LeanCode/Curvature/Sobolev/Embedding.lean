import Curvature.Sobolev.Interpolation
import Curvature.Sobolev.IntegralPlancherel
import Curvature.Sobolev.OrderZero
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Absolute inversion above the Sobolev threshold

The embedding of `sc:fourier:embedding` (a) is a pointwise inverse
integral of the unweighted frequency representative. The bound is the
one given by the exact reciprocal weight. The real case uses the
isometric inclusion and the same ambient representative.
-/

noncomputable section

open MeasureTheory FourierTransform Filter
open scoped ENNReal Real Topology

namespace Curvature.Sobolev
variable {s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem continuous_sup_eq_eLpNorm {f : Domain d → E} (hf : Continuous f) :
    (⨆ x, ‖f x‖ₑ) = eLpNorm f ∞ volume := by
  rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
  refine le_antisymm (iSup_le fun x ↦ ?_) essSup_le_iSup
  by_contra! h
  let c := essSup (fun x ↦ ‖f x‖ₑ) volume
  have hp := (isOpen_lt (continuous_const (y := c)) hf.enorm).measure_pos
    volume (show {y | c < ‖f y‖ₑ}.Nonempty from ⟨x, h⟩)
  have he : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ c := ENNReal.ae_le_essSup _
  exact hp.ne' (by simpa only [not_le] using ae_iff.mp he)

namespace Hs
section Complex
variable [InnerProductSpace ℂ E]

theorem frequency_integrable (hs : (d : ℝ) / 2 < s) (f : Hs s d E) :
    Integrable f.frequency := (weighted_l1 hs f.memLp_weighted).1

theorem frequency_l1_le (hs : (d : ℝ) / 2 < s) (f : Hs s d E) :
    eLpNorm f.frequency 1 volume ≤ embeddingConstant d s * ENNReal.ofReal ‖f‖ := by
  have he := (weighted_l1 hs f.memLp_weighted).2
  simp_rw [recover] at he
  change _ ≤ _ * ENNReal.ofReal ‖f.stored‖
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact he

/-- The weighted `L²` norm controls the actual `L¹` norm of the frequency
class, with both constants finite before real conversion. -/
theorem frequency_l1_norm [NeZero d] (hs : (d : ℝ) / 2 < s) (f : Hs s d E) :
    ‖(frequency_integrable hs f).toL1 _‖ ≤ (embeddingConstant d s).toReal * ‖f‖ := by
  have ht := ((embeddingConstant_lt_top_iff d s).mpr hs).ne
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ht ENNReal.ofReal_ne_top)
    (frequency_l1_le hs f)
  rw [Lp.norm_def, eLpNorm_congr_ae (frequency_integrable hs f).coeFn_toL1]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] using hb

/-- Evaluate the inverse transform using the unweighted representative.
The embedding statements below require `s > d / 2`. -/
def representative (f : Hs s d E) : Domain d → E := 𝓕⁻ f.frequency

theorem representative_integral (f : Hs s d E) (x : Domain d) :
    f.representative x = ∫ ξ, kernel (2 * π) ξ x • f.frequency ξ :=
  fourierInv_integral _ _

theorem representative_continuous (hs : (d : ℝ) / 2 < s) (f : Hs s d E) :
    Continuous f.representative := by
  rw [representative, Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (frequency_integrable hs f).comp_neg

theorem representative_decay (hs : (d : ℝ) / 2 < s) (f : Hs s d E) :
    Tendsto f.representative (cocompact (Domain d)) (𝓝 0) := by
  have hi := frequency_integrable hs f
  rw [representative, Real.fourierInv_eq_fourier_comp_neg]
  exact tendsto_integral_exp_inner_smul_cocompact _

theorem representative_bound [NeZero d] (hs : (d : ℝ) / 2 < s) (f : Hs s d E)
    (x : Domain d) : ‖f.representative x‖ ≤ (embeddingConstant d s).toReal * ‖f‖ := by
  have hi := frequency_integrable hs f
  rw [representative_integral, ← kernel_integral_congr hi.coeFn_toL1]
  exact (norm_kernel_integral_le _ _ _).trans (frequency_l1_norm hs f)

theorem representative_sup [NeZero d] (hs : (d : ℝ) / 2 < s) (f : Hs s d E) :
    (⨆ x, ‖f.representative x‖ₑ) = eLpNorm f.representative ∞ volume ∧
    eLpNorm f.representative ∞ volume ≤ embeddingConstant d s * ENNReal.ofReal ‖f‖ := by
  have he := continuous_sup_eq_eLpNorm (representative_continuous hs f)
  refine ⟨he, he ▸ ?_⟩
  apply iSup_le
  intro x
  have h := ENNReal.ofReal_le_ofReal (representative_bound hs f x)
  rw [ofReal_norm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((embeddingConstant_lt_top_iff d s).mpr hs).ne] at h
  exact h

variable [CompleteSpace E]

theorem representative_ae (hs : (d : ℝ) / 2 < s) (f : Hs s d E) (hs₀ : 0 ≤ s) :
    f.representative =ᵐ[volume] (physical hs₀ f : L2Class d E) := by
  let g := (𝓕 (physical hs₀ f) : L2Class d E)
  have hg := fourier_physical hs₀ f
  have hi := (frequency_integrable hs f).congr hg.symm
  have he := fourierInv_class_eq_ae g hi
  change (𝓕⁻ (𝓕 (physical hs₀ f)) : L2Class d E) =ᵐ[volume] _ at he
  rw [fourierInv_fourier_eq] at he
  refine Filter.EventuallyEq.trans ?_ he.symm
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [representative, Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
    exact Real.fourier_congr_ae hg.symm _

theorem representative_unique (hs : (d : ℝ) / 2 < s) (f : Hs s d E) {hs₀ : 0 ≤ s}
    {u : Domain d → E} (hu : Continuous u) (he : u =ᵐ[volume] physical hs₀ f) :
    u = f.representative :=
  (Continuous.ae_eq_iff_eq volume hu (representative_continuous hs f)).mp
    (he.trans (representative_ae hs f hs₀).symm)

end Complex

section Real
open Complexified
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The physical representative in the original real target. -/
def realRepresentative (f : realSpace s d E) : Domain d → E :=
  realPart E ∘ f.val.representative

theorem realRepresentative_continuous (hs : (d : ℝ) / 2 < s) (f : realSpace s d E) :
    Continuous (realRepresentative f) :=
  (realPart E).continuous.comp (representative_continuous hs f.val)

theorem realRepresentative_ae (hs : (d : ℝ) / 2 < s) (f : realSpace s d E) (hs₀ : 0 ≤ s) :
    realRepresentative f =ᵐ[volume] (realPhysical hs₀ f : L2Class d E) := by
  filter_upwards [representative_ae hs f.val hs₀, realPhysical_embed hs₀ f] with x hx he
  rw [realRepresentative, Function.comp_apply, hx, ← he, realPart_embed]

theorem embed_realRepresentative (hs : (d : ℝ) / 2 < s) (f : realSpace s d E) :
    (fun x ↦ embed (realRepresentative f x)) = f.val.representative := by
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ (d : ℝ) / 2).trans hs.le
  apply representative_unique hs f.val
    (embed.continuous.comp (realRepresentative_continuous hs f)) (hs₀ := hs₀)
  filter_upwards [realRepresentative_ae hs f hs₀, realPhysical_embed hs₀ f] with x hx he
  exact (congrArg embed hx).trans he

theorem realRepresentative_decay (hs : (d : ℝ) / 2 < s) (f : realSpace s d E) :
    Tendsto (realRepresentative f) (cocompact (Domain d)) (𝓝 0) := by
  simpa only [realRepresentative, map_zero] using
    ((realPart E).continuous.tendsto 0).comp (representative_decay hs f.val)

theorem realRepresentative_bound [NeZero d] (hs : (d : ℝ) / 2 < s)
    (f : realSpace s d E) (x : Domain d) :
    ‖realRepresentative f x‖ ≤ (embeddingConstant d s).toReal * ‖f‖ :=
  (norm_realPart_le _).trans (representative_bound hs f.val x)

theorem realRepresentative_unique (hs : (d : ℝ) / 2 < s) (f : realSpace s d E) {hs₀ : 0 ≤ s}
    {u : Domain d → E} (hu : Continuous u) (he : u =ᵐ[volume] realPhysical hs₀ f) :
    u = realRepresentative f :=
  (Continuous.ae_eq_iff_eq volume hu (realRepresentative_continuous hs f)).mp
    (he.trans (realRepresentative_ae hs f hs₀).symm)

end Real
end Hs
end Curvature.Sobolev
