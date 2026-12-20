import Curvature.Elliptic.GradientEstimates.Count
import Curvature.Elliptic.QuotientEnergy.Global
import Curvature.Elliptic.DifferenceQuotient.Smooth

/-!
# L² norm of the differentiated source

In `st:elliptic:potential-window:gradient` the nonzero multi-indices
in the Leibniz expansion need only lower derivatives of the gradient.
The order-zero coefficient is excluded from the operator norm bound.
-/

open Filter MeasureTheory Set Finset
open scoped ENNReal ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.GradientEstimates

open Sobolev Mixed QuotientEnergy
open Weighted (degree)

variable {j : ℕ} {α β : MultiIndex 3} {M : ℝ} {D : MultiIndex 3 → Field Point}
    {q : Field Mat}

theorem lower_degree (hα : degree α = j+1) (hβ : β ∈ (subindices α).erase 0) :
    degree (α-β) ≤ j := by
  obtain ⟨hne,hb⟩ := mem_erase.mp hβ
  have ht := mt Weighted.degree_eq_zero.mp hne
  have he : degree (α-β) + degree β = degree α := by
    unfold degree
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (mem_subindices.mp hb i)
  omega

def correction (q : Field Mat) (D : MultiIndex 3 → Field Point) (α : MultiIndex 3) : Field Point :=
  ∑ β ∈ (subindices α).erase 0, (binomial α β : ℝ) • act (derivs axis β q) (D (α-β))

theorem split_expansion (q : Field Mat) (D : MultiIndex 3 → Field Point) (α : MultiIndex 3) :
    spatialExpansion (DifferenceQuotient.matrixAction 3) q D α =
      act q (D α) + correction q D α := by
  funext x
  rw [spatialExpansion, ← add_sum_erase _ _ (by simp : (0 : MultiIndex 3) ∈ subindices α)]
  simp only [binomial_zero,derivs_zero,show α - 0 = α from funext fun _ => rfl, one_smul, Pi.add_apply,
    correction,Finset.sum_apply,Pi.smul_apply,Nat.cast_smul_eq_nsmul]
  rfl

theorem derivative_action {V : Field Point} (hq : Continuous q)
    (hb : ∀ᵐ x ∂volume, ‖euclideanOperator (q x)‖ ≤ M)
    (hM : 0 ≤ M) (hv : MemLp V 2 volume) :
    MemLp (act q V) 2 volume ∧ n₂ (act q V) ≤ M * n₂ V := by
  have hm : AEStronglyMeasurable (act q V) volume := by
    let B := DifferenceQuotient.matrixAction 3
    have hc : Continuous (fun p : Point × Point => B (q p.1) p.2) :=
      (B.continuous.comp (hq.comp continuous_fst)).clm_apply continuous_snd
    have hh := hc.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hv.1)
    exact hh
  have he : ∀ᵐ x ∂volume, ‖act q V x‖ ≤ M * ‖V x‖ :=
    hb.mono fun x hx => (euclideanOperator _).le_of_opNorm_le hx (V x)
  refine ⟨hv.of_le_mul hm he,?_⟩
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.2.ne)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hn
  exact hn

theorem correction_bound (hq : ContDiff ℝ ∞ q) (hM : 0 ≤ M)
    (hb : ∀ β : MultiIndex 3, β ≠ 0 → degree β ≤ j+1 →
      ∀ᵐ x ∂volume, ‖euclideanOperator (derivs axis β q x)‖ ≤ M)
    (hD : ∀ γ, degree γ ≤ j → MemLp (D γ) 2 volume) (hα : degree α = j+1) :
    MemLp (correction q D α) 2 volume ∧
    n₂ (correction q D α) ≤ (2 ^ (j+1) - 1) * M * total (fun γ => n₂ (D γ)) j := by
  let T := (subindices α).erase 0
  let A := fun β => act (derivs axis β q) (D (α-β))
  let B := fun β => (binomial α β : ℝ) • A β
  let N := total (fun γ => n₂ (D γ)) j
  have ha (β) (ht : β ∈ T) : MemLp (A β) 2 volume ∧ n₂ (A β) ≤ M * n₂ (D (α-β)) := by
    obtain ⟨hne,h⟩ := mem_erase.mp ht
    exact derivative_action (contDiffOn_univ.mp
      (smooth_derivs axis hq.contDiffOn isOpen_univ β)).continuous
      (hb β hne ((Weighted.degree_mono (mem_subindices.mp h)).trans_eq hα)) hM
      (hD _ (lower_degree hα ht))
  have hm (β) (ht : β ∈ T) : MemLp (B β) 2 volume :=
    (ha β ht).1.const_smul _
  have hn (β) (ht : β ∈ T) : n₂ (B β) ≤ (binomial α β : ℝ) * (M * N) := by
    have hl : n₂ (D (α-β)) ≤ N := single_le_sum (f := fun γ => n₂ (D γ))
      (fun _ _ => n₂_nonneg _) (Weighted.mem_indices.mpr (lower_degree hα ht))
    have he : n₂ (B β) = (binomial α β : ℝ) * n₂ (A β) := by
      simp only [n₂,B,eLpNorm_const_smul, ENNReal.toReal_mul,toReal_enorm,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [he]
    exact mul_le_mul_of_nonneg_left ((ha β ht).2.trans (mul_le_mul_of_nonneg_left hl hM))
      (Nat.cast_nonneg _)
  have hfin : ∀ β ∈ T, eLpNorm (B β) 2 volume ≠ ⊤ := fun β ht => (hm β ht).2.ne
  have hsum : MemLp (∑ β ∈ T, B β) 2 volume := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum _ hm
  refine ⟨hsum,?_⟩
  have hs := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin)
    (eLpNorm_sum_le (fun β ht => (hm β ht).1) (by norm_num : (1:ℝ≥0∞) ≤ 2))
  rw [ENNReal.toReal_sum hfin] at hs
  refine (hs.trans (sum_le_sum hn)).trans_eq ?_
  rw [← sum_mul, show (∑ β ∈ T, (binomial α β : ℝ)) = _ from nonzero_binomial α,
    hα, ← mul_assoc]

/-- The right hand side vector P, with the distinguished index k.
The scalar r denotes the derivative of order α−e_k, and F that of order α. -/
def source (k : Index) (r : Field ℝ) (F : Field Point)
    (q : Field Mat) (D : MultiIndex 3 → Field Point) (α : MultiIndex 3) : Field Point :=
  along k r + F + correction q D α

theorem source_bound (hq : ContDiff ℝ ∞ q) (hM : 0 ≤ M)
    (hb : ∀ β : MultiIndex 3, β ≠ 0 → degree β ≤ j+1 →
      ∀ᵐ x ∂volume, ‖euclideanOperator (derivs axis β q x)‖ ≤ M)
    (hD : ∀ γ, degree γ ≤ j → MemLp (D γ) 2 volume) (hα : degree α = j+1)
    {r : Field ℝ} {F : Field Point} (hr : MemLp r 2 volume) (hf : MemLp F 2 volume) (k : Index) :
    MemLp (source k r F q D α) 2 volume ∧
    n₂ (source k r F q D α) ≤ n₂ r + n₂ F +
      (2 ^ (j+1) - 1) * M * total (fun γ => n₂ (D γ)) j := by
  obtain ⟨hm,he⟩ := correction_bound hq hM hb hD hα
  have ha := mem_along k hr
  have h₁ : n₂ (along k r + F) ≤ n₂ (along k r) + n₂ F :=
    DifferenceQuotient.size_add ha hf
  rw [n₂_along] at h₁
  exact ⟨(ha.add hf).add hm,(DifferenceQuotient.size_add (ha.add hf) hm).trans (add_le_add h₁ he)⟩

theorem test_energy {a b : ℝ} (h : Ellipticity q a b M)
    {P G : Field Point} (hp : MemLp P 2 volume) (hg : MemLp G 2 volume)
    (he : ∀ v : DotH1 ℝ ℝ, (∫ x, ⟪act q G x,v.gradient x⟫) = -(∫ x, ⟪P x,v.gradient x⟫))
    (hw : ∃ w : DotH1 ℝ ℝ, G =ᵐ[volume] w.gradient) :
    a * n₂ G ≤ n₂ P := by
  obtain ⟨w,hw⟩ := hw
  have h₁ (U : Field Point) : (∫ x, ⟪U x,w.gradient x⟫) = ∫ x, ⟪U x,G x⟫ :=
    integral_congr_ae (hw.symm.mono fun _ hx => congrArg (fun z => ⟪_,z⟫) hx)
  have hc := coercive h hg
  have hh := he w
  rw [h₁,h₁] at hh
  rw [hh,sq,← mul_assoc] at hc
  rcases (n₂_nonneg G).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact n₂_nonneg _
  exact le_of_mul_le_mul_right (hc.trans ((neg_le_abs _).trans (cauchy hp hg))) hz

end Curvature.Elliptic.GradientEstimates
