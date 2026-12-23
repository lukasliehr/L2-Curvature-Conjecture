import Curvature.Elliptic.ReferenceChart.Spaces
import Curvature.Extension.Reference.Threshold

/-!
# The joined pair after the signed dilation

Lemma `st:fd180-3:dilated-cap`. For the joined fields `(g,k)` of the extension theorem the dilation
is `g₀(y) = g(4y)`, `k₀(y) = 4τk(4y)` with a sign τ. The weighted sum norm of the joined fields
bounds the size of the input on the unit ball. The dyadic envelope of the theorem is shifted by two
indices and continued as a constant below the index three.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Extension.Classical

open Final
open Curvature.Elliptic.ReferenceChart (weighted)
open Weighted (JetIndex Region degree exponent unweightedNorm)

section Norms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the unit ball a weight with exponent at least `-1` is at least one half. -/
theorem half_le_multiplier {ν : ℝ} {α : Weighted.Index} (hν : -1 ≤ exponent ν α) {x : X}
    (hx : ‖x‖ < 1) : 1/2 ≤ multiplier ν α x := by
  have hp : 1 ≤ p x := by
    unfold p
    linarith [norm_nonneg x]
  have hp' : p x ≤ 2 := by
    unfold p
    linarith
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hp hν)
  rw [Real.rpow_neg_one]
  exact (one_div (2:ℝ)).trans_le (inv_anti₀ (p_pos x) hp')

/-- The unweighted norm on the unit ball of a field with a smooth continuation is at most twice the
global weighted sum norm of the continuation. -/
theorem unweighted_le_weighted [CompleteSpace E] {s : ℕ} {ν : ℝ} (hν : ν ≤ -1/2) {f F : X → E}
    (hF : ContDiff ℝ ∞ F) (he : EqOn f F (B 1)) :
    unweightedNorm (B 1) s f ≤ 2 * weighted s ν F := by
  have hl (U : Region) : Weighted.LocalSobolev U s F :=
    Weighted.classical_localSobolev
      (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl s)).contDiffOn
  have hd (α : JetIndex s) : Weighted.derivative (B 1) α.val f =ᵐ[Weighted.vol (B 1)]
      Weighted.derivative ⊤ α.val F := by
    have hα := Weighted.mem_indices.mp α.property
    have h₁ := (hl (B 1)).partial hα
    have h₂ : f =ᵐ[Weighted.vol (B 1)] F := by
      filter_upwards [ae_restrict_mem (B 1).isOpen.measurableSet] with x hx using he hx
    exact (Weighted.derivative_unique (h₁.congr h₂.symm .rfl)).trans
      ((hl ⊤).derivative_restrict le_top hα)
  refine le_trans (b := ∑ α : JetIndex s, eLpNorm (Weighted.derivative (B 1) α.val f) 2
    (Weighted.vol (B 1))) ?_ ?_
  · apply Weighted.le_of_sq_eNorm
    rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le
  rw [weighted,sumNorm,Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [eLpNorm_congr_ae (hd α),termNorm]
  have hm : Weighted.vol (B 1) ≤ Weighted.vol ⊤ := by
    rw [Weighted.vol_top]
    exact Measure.restrict_le_self
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_mono_measure _ hm) 2)
  have h₂ : (2:ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  rw [show (2:ℝ≥0∞) * eLpNorm (term ⊤ ν α.val F) 2 (Weighted.vol (B 1)) =
    ENNReal.ofReal 2 * eLpNorm (term ⊤ ν α.val F) 2 (Weighted.vol (B 1)) from
      congrArg (· * _) h₂]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
  filter_upwards [ae_restrict_mem (B 1).isOpen.measurableSet] with x hx
  have hx' : ‖x‖ < 1 := hx
  have hq : -1 ≤ exponent ν α.val := by
    unfold exponent
    linarith [Nat.cast_nonneg (α := ℝ) (degree α.val)]
  have h := half_le_multiplier hq hx'
  rw [term,norm_smul,Real.norm_of_nonneg (multiplier_pos ν α.val x).le,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

theorem holderNorm_neg (K : Set X) (m : ℕ) (α : ℝ) (u : X → E) :
    holderNorm K m α (fun x => -u x) = holderNorm K m α u := by
  have hd (l : List X) : Sobolev.directional l (fun x => -u x) =
      fun x => -Sobolev.directional l u x := by
    induction l with
    | nil => rfl
    | cons w l ih =>
      funext x
      change fderiv ℝ (Sobolev.directional l fun x => -u x) x w =
        -(fderiv ℝ (Sobolev.directional l u) x w)
      rw [ih,fderiv_fun_neg]
      rfl
  have hp (β : Weighted.Index) : classicalPartial β (fun x => -u x) =
      fun x => -classicalPartial β u x := hd _
  have hs (x y : E) : ‖-x - -y‖ = ‖x-y‖ := by
    rw [neg_sub_neg,norm_sub_rev]
  unfold holderNorm holderSeminorm
  simp only [hp,enorm_neg,hs]

end Norms

/-- The envelope of the dilated pair, constant up to the index three. -/
def dilatedEnvelope (δ : ℝ) (j : ℕ) : ℝ := envelope δ (max 5 (j+2))

section Envelope

variable {δ : ℝ} (hδ : 0 ≤ δ)

include hδ in
theorem envelope_nonneg (j : ℕ) : 0 ≤ envelope δ j :=
  mul_nonneg hδ (Real.rpow_nonneg (radius_pos j).le _)

include hδ in
theorem dilatedEnvelope_nonneg (j : ℕ) : 0 ≤ dilatedEnvelope δ j := envelope_nonneg hδ _

include hδ in
theorem envelope_step (j : ℕ) : envelope δ (j+1) ∈ Icc (1/2 * envelope δ j) (envelope δ j) := by
  have h₀ := envelope_nonneg hδ j
  have h₁ := envelope_nonneg hδ (j+1)
  have h : 2 * envelope δ (j+1) ^ 2 = envelope δ j ^ 2 := by
    rw [envelope_sq,envelope_sq,pow_succ]
    ring
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith) h₁ |>.2,abs_le_of_sq_le_sq' (by nlinarith) h₀ |>.2⟩

include hδ in
/-- Neighbouring entries differ at most by the factor two. -/
theorem dilatedEnvelope_step (j : ℕ) : dilatedEnvelope δ (j+1) ∈
    Icc (1/2 * dilatedEnvelope δ j) (2 * dilatedEnvelope δ j) := by
  have h₀ := dilatedEnvelope_nonneg hδ j
  rcases le_or_gt 3 j with hj | hj
  · have h₁ : max 5 (j+2) = j+2 := max_eq_right (by omega)
    have h₂ : max 5 (j+1+2) = j+2+1 := max_eq_right (by omega)
    have h := envelope_step hδ (j+2)
    rw [dilatedEnvelope,h₁] at h₀
    rw [dilatedEnvelope,dilatedEnvelope,h₁,h₂]
    exact ⟨h.1,h.2.trans (by linarith)⟩
  · have h : dilatedEnvelope δ (j+1) = dilatedEnvelope δ j := by
      rw [dilatedEnvelope,dilatedEnvelope,max_eq_left (by omega),max_eq_left (by omega)]
    rw [h]
    exact ⟨by linarith,by linarith⟩

/-- The square sum is at most the one of the envelope from the index three. -/
theorem dilatedEnvelope_square (δ : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, dilatedEnvelope δ j ^ 2 ≤ δ ^ 2 / 4 := by
  have hs (j : ℕ) : dilatedEnvelope δ (j+3) ^ 2 = 1/4 * envelope δ (j+3) ^ 2 := by
    rw [dilatedEnvelope,max_eq_right (by omega),envelope_sq,envelope_sq]
    ring
  have hsum : HasSum (fun j => dilatedEnvelope δ (j+3) ^ 2) (1/4 * (δ^2/4)) := by
    simp only [hs]
    exact (envelope_sum_sq δ).mul_left (1/4)
  have h := (hasSum_nat_add_iff (f := fun j => dilatedEnvelope δ j ^ 2) 3).mp hsum
  refine (h.summable.sum_le_tsum _ fun j _ => sq_nonneg _).trans ?_
  rw [h.tsum_eq]
  have h₀ (j : ℕ) (hj : j < 3) : dilatedEnvelope δ j ^ 2 = δ^2 * (1/2)^5 := by
    rw [dilatedEnvelope,max_eq_left (by omega),envelope_sq]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h₀ 0 (by norm_num),h₀ 1 (by norm_num),
    h₀ 2 (by norm_num)]
  nlinarith only [sq_nonneg δ]

end Envelope

namespace ReferenceData

variable {c : Choices} {S : Setup c} (Z : ReferenceData S)

/-- The sum of the weighted norms of the joined fields at orders and weights `(2,-1/2)`,
`(1,-3/2)`. -/
def weightedSum : ℝ≥0∞ :=
  weighted 2 (-1/2) (fun x => Z.g x - eSym) +
    weighted 1 (-3/2) Z.k

/-- The dilated metric. -/
def dilatedMetric (y : X) : Sym := Z.g ((4:ℝ) • y)

/-- The dilated second form with the sign τ. -/
def dilatedSecond (τ : ℝ) (y : X) : Sym := (4*τ) • Z.k ((4:ℝ) • y)

theorem weightedSum_finite : Z.weightedSum < ⊤ := by
  have h := Z.conclusion.2.1.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top Z.input.δ_finite)
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp h
  exact ENNReal.add_lt_top.mpr
    ⟨(norm_comparisons ⊤ 2 (-1/2) _).1.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₁),
      (norm_comparisons ⊤ 1 (-3/2) _).1.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂)⟩

/-- The size of the input is at most twice the weighted sum. -/
theorem input_le : Z.input.δ ≤ 2 * Z.weightedSum := by
  have hs : (B 1 : Set X) ⊆ closedBall 0 1 := unitBall_subset
  rw [weightedSum,mul_add]
  refine add_le_add (unweighted_le_weighted le_rfl (Z.fields.g_smooth.sub contDiff_const)
    fun x hx => ?_) (unweighted_le_weighted (by norm_num) Z.fields.k_smooth fun x hx => ?_)
  · exact congrArg (· - eSym) (Z.agreement.1 (hs hx)).symm
  · exact (Z.agreement.2 (hs hx)).symm

theorem input_real : Z.input.δ.toReal ≤ 2 * Z.weightedSum.toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top Z.weightedSum_finite.ne)
    Z.input_le
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofNat] at h

/-- **Lemma** `st:fd180-3:dilated-cap`. The sequence a does not depend on the sign τ and the order
q, and its square sums are bounded over every finite initial segment. -/
theorem dilated_cap {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
    let d := Z.weightedSum
    let C := extensionConstant S.C_low
    d < ⊤ ∧ Z.input.δ ≤ 2 * d ∧ Elliptic Z.dilatedMetric ∧
    (∀ y, ‖Z.dilatedMetric y - eSym‖ ≤ 2 * C * d.toReal) ∧
    ∃ a : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧
      (∀ N, ∑ j ∈ Finset.range N, a j ^ 2 ≤ (2 * √C * d.toReal) ^ 2) ∧
      (∀ j, a (j+1) ∈ Icc (1/2 * a j) (2 * a j)) ∧
      ∀ j, 3 ≤ j → ∀ q : ℕ,
        holderNorm shellA q c.α (fun z => Z.dilatedMetric (radius j • z) - eSym) +
          holderNorm shellA q c.α (fun z => radius j • Z.dilatedSecond τ (radius j • z)) ≤
            ENNReal.ofReal (1/2 * S.Cann q * radius j ^ (-1/2:ℝ) * a j) := by
  intro d C
  have hC : 2 ≤ C := extensionConstant_ge S.C_low_ge
  have hδ : 0 ≤ Z.input.δ.toReal := ENNReal.toReal_nonneg
  have hd := Z.input_real
  refine ⟨Z.weightedSum_finite,Z.input_le,fun y => Z.fields.elliptic ((4:ℝ) • y),fun y => ?_,
    dilatedEnvelope Z.input.δ.toReal,dilatedEnvelope_nonneg hδ,fun N => ?_,
      dilatedEnvelope_step hδ,fun j hj q => ?_⟩
  · have h := Z.conclusion.2.1.2 ((4:ℝ) • y)
    have hp : 1 ≤ p ((4:ℝ) • y) ^ (1/2:ℝ) :=
      Real.one_le_rpow (by unfold p; linarith [norm_nonneg ((4:ℝ) • y)]) (by norm_num)
    refine (le_mul_of_one_le_left (norm_nonneg _) hp).trans (h.trans ?_)
    have h₁ := mul_le_mul_of_nonneg_left hd (zero_le_two.trans hC)
    change C * Z.input.δ.toReal ≤ 2 * C * d.toReal
    linarith
  · refine (dilatedEnvelope_square _ N).trans ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (zero_le_two.trans hC)]
    have h₁ : Z.input.δ.toReal ^ 2 ≤ (2 * d.toReal) ^ 2 := pow_le_pow_left₀ hδ hd 2
    nlinarith [sq_nonneg d.toReal]
  · have h := (Z.conclusion.2.2.2.2 q).2.1 (j+2) (by omega)
    have hr : radius (j+2) = 4 * radius j := by
      rw [radius,radius,pow_add]
      ring
    have e₁ : (fun z => Z.dilatedMetric (radius j • z) - eSym) =
        fun z => Z.g (radius (j+2) • z) - eSym := by
      funext z
      rw [dilatedMetric,smul_smul,hr]
    have e₂ : holderNorm shellA q c.α (fun z => radius j • Z.dilatedSecond τ (radius j • z)) =
        holderNorm shellA q c.α (fun z => radius (j+2) • Z.k (radius (j+2) • z)) := by
      have he : (fun z => radius j • Z.dilatedSecond τ (radius j • z)) =
          fun z => τ • radius (j+2) • Z.k (radius (j+2) • z) := by
        funext z
        rw [dilatedSecond,smul_smul,smul_smul,smul_smul,hr]
        congr 1
        ring
      rw [he]
      rcases hτ with rfl | rfl
      · simp only [one_smul]
      · simp only [neg_one_smul]
        exact holderNorm_neg _ _ _ _
    rw [e₁,e₂]
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    change S.Cann q * radius (j+2) ^ (-1/2:ℝ) * envelope Z.input.δ.toReal (j+2) = _
    have hq : radius (j+2) ^ (-1/2:ℝ) = 1/2 * radius j ^ (-1/2:ℝ) := by
      rw [hr,Real.mul_rpow (by norm_num) (radius_pos j).le]
      congr 1
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num,← Real.rpow_mul zero_le_two]
      norm_num [Real.rpow_neg_one]
    rw [hq,dilatedEnvelope,max_eq_right (by omega : 5 ≤ j+2)]
    ring

end ReferenceData
end Curvature.Extension.Classical
