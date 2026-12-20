import Curvature.Sobolev.EmbeddingDerivative
import Curvature.Sobolev.RealSobolev

/-!
# The Sobolev embedding on the real fixed space

For `sc:fourier:embedding` (b) the multiplier symmetry is proved on
the frequency representatives and differentiation takes place over ℝ.
The same physical representative is used at every derivative order.
-/

noncomputable section

open MeasureTheory FourierTransform Filter
open scoped ENNReal Real Topology

namespace Curvature.Sobolev.Hs

variable {s : ℝ} {d k : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem partial_ae [InnerProductSpace ℂ E] [CompleteSpace E]
    (hs : (k : ℝ) + d / 2 < s) (f : Hs s d E) {α : MultiIndex d}
    (ha : (∑ j, α j) ≤ k) :
    directional (coordinateDirections α) f.representative =ᵐ[volume]
      physical ((by positivity : 0 ≤ (d : ℝ) / 2).trans (derivative_threshold hs ha).le)
        (partialClass α f) := by
  rw [partial_representative hs f ha]
  exact representative_ae (derivative_threshold hs ha) _ _

theorem derivative_integrable [InnerProductSpace ℂ E] (hs : (k : ℝ) + d / 2 < s)
    (f : Hs s d E) {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) (x : Domain d) :
    Integrable fun ξ ↦ kernel (2 * π) ξ x • multiSymbol α ξ • f.frequency ξ :=
  integrable_kernel_smul
    ((frequency_integrable (derivative_threshold hs ha) (partialClass α f)).congr
       (frequency_partialClass α f)) _ _

open Complexified

variable [InnerProductSpace ℝ E]

/-- Every multi-index derivative is still in the real subspace. -/
theorem partialClass_real (α : MultiIndex d) (f : realSpace s d E) :
    partialClass α f.val ∈ realSpace (s - ((∑ j, α j : ℕ) : ℝ)) d E := by
  rw [mem_realSpace_iff_ae _ (frequency_partialClass α f.val)]
  have he := (mem_realSpace_iff_ae f.val Filter.EventuallyEq.rfl).mp f.property
  filter_upwards [he] with ξ hξ
  rw [derivativeFrequency, derivativeFrequency, conjugate_smul, multiSymbol_neg,
    starRingEnd_self_apply, hξ]

def realPartialClass (α : MultiIndex d) (f : realSpace s d E) :
    realSpace (s - ((∑ j, α j : ℕ) : ℝ)) d E :=
  ⟨partialClass α f.val, partialClass_real α f⟩

variable [FiniteDimensional ℝ E]

theorem realRepresentative_contDiff (hs : (k : ℝ) + d / 2 < s) (f : realSpace s d E) :
    ContDiff ℝ k (realRepresentative f) :=
  (realPart E).contDiff.comp (representative_contDiff hs f.val)

theorem realRepresentative_integral (hs : (d : ℝ) / 2 < s) (f : realSpace s d E) (x : Domain d) :
    embed (realRepresentative f x) = ∫ ξ, kernel (2 * π) ξ x • f.val.frequency ξ :=
  (congrFun (embed_realRepresentative hs f) x).trans (representative_integral f.val x)

theorem realRepresentative_sup [NeZero d] (hs : (d : ℝ) / 2 < s) (f : realSpace s d E) :
    (⨆ x, ‖realRepresentative f x‖ₑ) = eLpNorm (realRepresentative f) ∞ volume ∧
    eLpNorm (realRepresentative f) ∞ volume ≤ embeddingConstant d s * ENNReal.ofReal ‖f‖ := by
  have he := continuous_sup_eq_eLpNorm (realRepresentative_continuous hs f)
  refine ⟨he, he ▸ ?_⟩
  apply iSup_le
  intro x
  have h := ENNReal.ofReal_le_ofReal (realRepresentative_bound hs f x)
  rw [ofReal_norm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((embeddingConstant_lt_top_iff d s).mpr hs).ne] at h
  exact h

theorem real_partial_representative (hs : (k : ℝ) + d / 2 < s) (f : realSpace s d E)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) :
    directional (coordinateDirections α) (realRepresentative f) =
      realRepresentative (realPartialClass α f) := by
  let vs := coordinateDirections α
  have hlen : vs.length ≤ k := by simpa only [vs, coordinateDirections_length] using ha
  have hd := representative_contDiff hs f.val
  funext x
  have ht := directional_eq_iteratedFDeriv isOpen_univ
    (realRepresentative_contDiff hs f).contDiffOn hlen vs.get (Set.mem_univ x)
  have hc := directional_eq_iteratedFDeriv isOpen_univ hd.contDiffOn hlen vs.get (Set.mem_univ x)
  dsimp only at ht hc
  rw [List.ofFn_get] at ht hc
  change directional vs (realRepresentative f) x = _
  rw [ht, realRepresentative, (realPart E).iteratedFDeriv_comp_left hd.contDiffAt
    (Nat.cast_le.mpr hlen)]
  change realPart E (iteratedFDeriv ℝ vs.length f.val.representative x vs.get) = _
  rw [← hc]
  unfold vs
  rw [partial_representative hs f.val ha]
  rfl

theorem real_partial_integral (hs : (k : ℝ) + d / 2 < s) (f : realSpace s d E)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) (x : Domain d) :
    embed (directional (coordinateDirections α) (realRepresentative f) x) =
      ∫ ξ, kernel (2 * π) ξ x • multiSymbol α ξ • f.val.frequency ξ := by
  rw [real_partial_representative hs f ha, realRepresentative_integral (derivative_threshold hs ha)]
  exact kernel_integral_congr (frequency_partialClass α f.val) _ _

theorem real_partial_decay (hs : (k : ℝ) + d / 2 < s) (f : realSpace s d E)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) :
    Continuous (directional (coordinateDirections α) (realRepresentative f)) ∧
      Tendsto (directional (coordinateDirections α) (realRepresentative f))
        (cocompact (Domain d)) (𝓝 0) := by
  rw [real_partial_representative hs f ha]
  exact ⟨realRepresentative_continuous (derivative_threshold hs ha) _,
    realRepresentative_decay (derivative_threshold hs ha) _⟩

theorem real_partial_bound [NeZero d] (hs : (k : ℝ) + d / 2 < s) (f : realSpace s d E)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) (x : Domain d) :
    ‖directional (coordinateDirections α) (realRepresentative f) x‖ ≤
      (embeddingConstant d (s - ((∑ j, α j : ℕ) : ℝ))).toReal * ‖f‖ ∧
    (embeddingConstant d (s - ((∑ j, α j : ℕ) : ℝ))).toReal * ‖f‖ ≤
      (embeddingConstant d (s - k)).toReal * ‖f‖ := by
  rw [← Complexified.embed.norm_map, real_partial_integral hs f ha, ← partial_integral hs f.val ha]
  exact partial_bound hs f.val ha x

end Curvature.Sobolev.Hs
