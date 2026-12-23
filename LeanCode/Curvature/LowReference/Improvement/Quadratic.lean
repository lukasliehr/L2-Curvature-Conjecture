import Curvature.LowReference.Improvement.Leaves
import Curvature.LowReference.Prefix.Screens
import Curvature.LowReference.Trilinear.Result

/-!
# The products with the connection and the scalar constant

For step 2 of Lemma `st:fd180-2:uniform`. The section gradients of A, `dB` and `TB` on the full
faces are bounded by `Cε` and their spatial derivatives on the leaves by `Cm`. With the radial data
of the representation the bilinear lemma gives `Φ₅,Φ₆,Φ₇ ≤ Cεm ≤ Cm²` and `Φ₈^ref(S) ≤ Cε`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Sphere)
open Initial.Annulus (Parameters)
open Optical.NormalData (Sign)
open Strategy (Pair)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The cut with `r = 0` and `s = S` is the full face. -/
theorem Record.cutMeasure_full {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)
    (σ : Sign) (θ : Sphere) (v : ℝ) : N.cutMeasure 0 N.S σ θ v = N.phases.face σ θ v := by
  have hu : {q : N.datum.framed.times × Angular.Space | q.1.val ∈ Icc 0 N.S} = univ :=
    eq_univ_of_forall fun q => q.1.property
  rw [Record.cutMeasure,hu,Measure.restrict_univ]

/-- The constant of the bilinear step. -/
def bilinearCost (CP Cs Cz : ℝ) : ℝ := bilinearConstant*(3*CP*Cs+3*Cz^2+CP)

variable {Q : PrefixChoices p} {δ M d ε CP Cs Cz : ℝ} {N : Prefix.{u} Q M d ε}

/-- The screens are at most `3C_sε` on every full face, and the spatial derivatives are at most
`3C_zm` on every leaf, for each of the arrays A, `dB` and `TB`. -/
theorem Prefix.ScreenBounds.arrays (S : N.ScreenBounds Cs) (H : SmallSizes δ M ε) (hδ : δ ≤ 1)
    (hs : 0 ≤ Cs) (hz : 0 ≤ Cz) (h₂ : N.RemainderBounds Cz) :
    let J := ENNReal.ofReal (3*Cs*ε)
    let E := ENNReal.ofReal (3*Cz*(M*ε))
    N.record.ArrayBounds N.record.datum.framed.pairs J E ∧
      N.record.ArrayBounds (N.record.datum.framed.d N.record.potentials) J E ∧
      N.record.ArrayBounds (N.record.datum.framed.dt N.record.potentials) J E := by
  intro J E
  have hε : 0 ≤ ε := H.pos.le
  have hm₀ : 0 ≤ M*ε := N.record.q.m_pos.le
  have hq : (M*ε)^2 ≤ M*(M*ε)^2 := le_mul_of_one_le_left (sq_nonneg _) H.one_le
  have hJ : ENNReal.ofReal (Cs*(ε+M*(M*ε)^2+(M*ε)^2)) ≤ J := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h : ε+M*(M*ε)^2+(M*ε)^2 ≤ 3*ε := by linarith [H.quadratic]
    have := mul_le_mul_of_nonneg_left h hs
    linarith
  have hJ' : ENNReal.ofReal (Cs*(ε+M*(M*ε)^2)) ≤ J := by
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hs)).trans hJ
    linarith [sq_nonneg (M*ε)]
  have hE : ENNReal.ofReal (Cz*(M*ε)) ≤ E := by
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg hz hm₀
    linarith
  have h (σ : Sign) (θ : Sphere) (v : ℝ) :
      eLpNorm (N.record.phases.screen σ θ (N.record.datum.framed.dt N.record.potentials)) 2
          (N.record.phases.face σ θ v) +
        eLpNorm (N.record.phases.screen σ θ N.record.datum.framed.pairs) 2
          (N.record.phases.face σ θ v) ≤ J := by
    rw [← N.record.cutMeasure_full σ θ v]
    refine le_trans ?_ (S.sections.trans hJ)
    exact le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le v (le_iSup_of_le 0
      (le_iSup_of_le N.record.S le_rfl))))
  exact ⟨⟨fun σ θ v => le_add_self.trans (h σ θ v),
      fun t ht => h₂.connection_leaf ht hz (H.size.trans hδ)⟩,
    ⟨fun σ θ v => (N.record.full_le_screenNorm _ σ θ v).trans
      ((le_add_self.trans S.hessian).trans hJ'),
      fun t ht => (h₂.potential_leaf ht).2.1.trans hE⟩,
    ⟨fun σ θ v => le_self_add.trans (h σ θ v),fun t ht => (h₂.potential_leaf ht).2.2.trans hE⟩⟩

/-- The bilinear part of step 2 of Lemma `st:fd180-2:uniform`. -/
theorem bilinear_step (N : Prefix.{u} Q M d ε)
    (X : ∀ a : Fin 3 × Pair, N.record.datum.geometry.RadialData (N.record.potentials a))
    (H : SmallSizes δ M ε) (hδ : δ ≤ 1) (hP : 1 ≤ CP) (hs : 1 ≤ Cs) (hz : 1 ≤ Cz)
    (hB : ENNReal.ofReal (∑ a, (X a).budget) + N.record.remainderNorm ≤ ENNReal.ofReal (CP*ε))
    (S : N.ScreenBounds Cs) (h₂ : N.RemainderBounds Cz) :
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b5) +
      N.record.datum.R.Φ N.record.length.1 le_rfl (some .b6) ≤
        ENNReal.ofReal (bilinearCost CP Cs Cz*(M*ε)^2) ∧
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b7) ≤
      ENNReal.ofReal (bilinearCost CP Cs Cz*(M*ε)^2) ∧
    N.record.datum.R.Φ N.record.length.1 le_rfl (some .b8') ≤
      ENNReal.ofReal (bilinearCost CP Cs Cz*ε) := by
  have hc : 0 ≤ bilinearConstant := zero_le_one.trans one_le_bilinearConstant
  have hP₀ : 0 ≤ CP := zero_le_one.trans hP
  have hs₀ : 0 ≤ Cs := zero_le_one.trans hs
  have hz₀ : 0 ≤ Cz := zero_le_one.trans hz
  have hε : 0 ≤ ε := H.pos.le
  have hm₀ : 0 ≤ M*ε := N.record.q.m_pos.le
  have hm₁ : M*ε ≤ 1 := H.size.trans hδ
  have he : ε ≤ M*ε := le_mul_of_one_le_left hε H.one_le
  have he₂ : ε*ε ≤ (M*ε)^2 := by
    rw [sq]
    exact mul_le_mul he he hε hm₀
  have he₃ : ε*(M*ε) ≤ (M*ε)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right he hm₀
  have he₄ : (M*ε)^2*(M*ε) ≤ (M*ε)^2 := mul_le_of_le_one_right (sq_nonneg _) hm₁
  obtain ⟨b₈,b₅,b₇⟩ := bilinear_improvement N X
  obtain ⟨hA,hd,hT⟩ := S.arrays H hδ hs₀ hz₀ h₂
  have p₁ := le_self_add.trans hB
  have p₂ := (h₂.error_time hz₀).2
  have q₁ : 0 ≤ CP*Cs := mul_nonneg hP₀ hs₀
  have q₂ : 0 ≤ Cz^2 := sq_nonneg _
  refine ⟨?_,?_,?_⟩
  · refine (b₅ _ _ hA hd hT).trans ((mul_le_mul_right (add_le_add (mul_le_mul_left p₁ _)
      (mul_le_mul_left p₂ _)) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have r₁ := mul_le_mul_of_nonneg_left he₂ q₁
    have r₂ := mul_le_mul_of_nonneg_left he₄ q₂
    have r₃ : 0 ≤ CP*(M*ε)^2 := mul_nonneg hP₀ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (c := (3*CP*Cs+3*Cz^2+CP)*(M*ε)^2) ?_ hc).trans_eq ?_
    · linarith
    · rw [bilinearCost]
      ring
  · refine (b₇.trans (mul_le_mul_left (mul_le_mul_right p₁ _) _)).trans ?_
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have r₁ := mul_le_mul_of_nonneg_left he₃ hP₀
    have r₂ : 0 ≤ CP*Cs*(M*ε)^2 := mul_nonneg q₁ (sq_nonneg _)
    have r₃ : 0 ≤ Cz^2*(M*ε)^2 := mul_nonneg q₂ (sq_nonneg _)
    refine (mul_assoc bilinearConstant (CP*ε) (M*ε)).trans_le ((mul_le_mul_of_nonneg_left
      (c := (3*CP*Cs+3*Cz^2+CP)*(M*ε)^2) ?_ hc).trans_eq ?_)
    · linarith
    · rw [bilinearCost]
      ring
  · refine (b₈.trans (mul_le_mul_right hB _)).trans ?_
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [bilinearCost,mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hε) hc
    linarith

end Curvature.NormalRecord
