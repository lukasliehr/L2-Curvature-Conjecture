import Curvature.Einstein.EuclideanNorms.Basic
import Curvature.Sobolev.PhysicalInterpolation

/-!
# Distributing one high Sobolev norm

For `st:fd029-1:tame-product`, use the real Fourier comparisons at the
three orders 2, 2+j and r. Summing interpolation exponents before
estimating their product avoids dividing by the low norm. This includes
a vanishing field and the endpoint r = 2.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein.Tame

open Weighted (X MemSobolev unweightedNorm)
open Extension.Classical.Boundary (unweighted_mono)

variable {ι : Type*} {r j : ℕ}

def share (r j : ℕ) : ℝ := (j:ℝ) / ((r-2:ℕ):ℝ)

theorem share_nonneg (r j : ℕ) : 0 ≤ share r j := by unfold share; positivity

theorem share_le (hj : j ≤ r-2) : share r j ≤ 1 := by
  by_cases h : r-2 = 0
  · simp [share,h]
  · have hp : (0:ℝ) < ((r-2:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (div_le_one hp).mpr (by exact_mod_cast hj)

private theorem share_sum {S : Finset ι} {c : ι → ℕ} (hc : ∑ i ∈ S, c i ≤ r-2) :
    ∑ i ∈ S, share r (c i) ≤ 1 := by
  simpa only [share,Nat.cast_sum,Finset.sum_div] using share_le hc

private theorem blend (hr : 2 ≤ r) (hj : j ≤ r-2) :
    Sobolev.blend 2 r (share r j) = ((2+j:ℕ):ℝ) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have hz : j = 0 := by omega
    simp [Sobolev.blend,hz,share]
  · have hpos : (2:ℝ) < r := by exact_mod_cast h
    rw [Sobolev.blend,share,Nat.cast_sub hr]
    push_cast
    field_simp [(sub_pos.mpr hpos).ne']
    ring

private theorem powers (S : Finset ι) (hs : S.Nonempty) (θ : ι → ℝ)
    (ht : ∀ i ∈ S, 0 ≤ θ i ∧ θ i ≤ 1) (hr : ∑ i ∈ S, θ i ≤ 1)
    {A B : ℝ} (ha : 0 ≤ A) (hab : A ≤ B) :
    ∏ i ∈ S, (A ^ (1-θ i) * B ^ θ i) ≤ A ^ (S.card-1) * B := by
  let t := ∑ i ∈ S, θ i
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun i hi => (ht i hi).1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr hr
  have hb := ha.trans hab
  have he : ∑ i ∈ S, (1-θ i) = ((S.card-1:ℕ):ℝ) + (1-t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul, Nat.cast_sub
      (show 1 ≤ S.card from Finset.card_pos.mpr hs),Nat.cast_one]
    unfold t
    ring
  rw [Finset.prod_mul_distrib,
    ← Real.rpow_sum_of_nonneg ha (fun i hi => sub_nonneg.mpr (ht i hi).2),
    ← Real.rpow_sum_of_nonneg hb (fun i hi => (ht i hi).1),he,
    Real.rpow_add_of_nonneg ha (by positivity) ht1,Real.rpow_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab ht1) (Real.rpow_nonneg hb t)).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg hb ht1 ht0,sub_add_cancel,Real.rpow_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → E}

private theorem class_bound {s : ℕ} (hf : MemSobolev ⊤ r f) (hs : s ≤ r) :
    ∃ u : Sobolev.Hs.realSpace (s:ℝ) 3 E,
      ⇑(Sobolev.Hs.realPhysical (Nat.cast_nonneg s) u) =ᵐ[volume] f ∧
      (unweightedNorm ⊤ s f).toReal ≤ ‖u‖ ∧
      ‖u‖ ≤ 2 ^ r * (unweightedNorm ⊤ s f).toReal := by
  obtain ⟨u,hu,hl,hh⟩ := (hf.lower_order hs).exists_realSpace
  refine ⟨u,hu,le_of_sq_le_sq hl (norm_nonneg _),?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,pow_right_comm,show (2:ℝ)^2 = 4 by norm_num]
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (sq_nonneg _))

theorem interpolate (hr : 2 ≤ r) (hf : MemSobolev ⊤ r f) (hj : j ≤ r-2) :
    (unweightedNorm ⊤ (2+j) f).toReal ≤ (2:ℝ)^r *
      ((unweightedNorm ⊤ 2 f).toReal ^ (1-share r j) *
        (unweightedNorm ⊤ r f).toReal ^ share r j) := by
  obtain ⟨u,hu,_,hb⟩ := class_bound hf hr
  obtain ⟨v,hv,_,hc⟩ := class_bound hf le_rfl
  obtain ⟨w,hw,hl,_⟩ := class_bound hf (show 2+j ≤ r by omega)
  have he := Sobolev.interpolation_base (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr hr) (share_nonneg r j) (share_le hj)
    (by simpa only [Nat.cast_ofNat] using blend hr hj) u v w hu hv hw
  have ht := share_nonneg r j
  have ht' := sub_nonneg.mpr (share_le hj)
  refine hl.trans (he.trans ((mul_le_mul
    (Real.rpow_le_rpow (norm_nonneg _) hb ht') (Real.rpow_le_rpow (norm_nonneg _) hc ht)
      (by positivity) (by positivity)).trans_eq ?_))
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    mul_mul_mul_comm,← Real.rpow_add_of_nonneg (by positivity) ht' ht,
    sub_add_cancel,Real.rpow_one]

theorem distribute {S : Finset ι} (hs : S.Nonempty) {c : ι → ℕ}
    (hr : 2 ≤ r) (hf : MemSobolev ⊤ r f) (hc : ∑ i ∈ S, c i ≤ r-2) :
    ∏ i ∈ S, unweightedNorm ⊤ (2+c i) f ≤
      ((2:ℝ≥0∞)^r)^S.card * (unweightedNorm ⊤ 2 f ^ (S.card-1) * unweightedNorm ⊤ r f) := by
  have hj (i) (hi : i ∈ S) : c i ≤ r-2 :=
    (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hi).trans hc
  have hu := (hf.lower_order hr).2
  have hfin : ∏ i ∈ S, unweightedNorm ⊤ (2+c i) f ≠ ⊤ :=
    ENNReal.prod_ne_top fun i hi => (hf.lower_order (show 2+c i ≤ r by have := hj i hi; omega)).2.ne
  have hfin' := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (n := r)) (n := S.card))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hu.ne (n := S.card-1)) hf.2.ne)
  apply (ENNReal.toReal_le_toReal hfin hfin').mp
  rw [ENNReal.toReal_prod]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  refine (Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
    (fun i hi => interpolate hr hf (hj i hi))).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (powers S hs (fun i => share r (c i))
    (fun i hi => ⟨share_nonneg _ _,share_le (hj i hi)⟩) (share_sum hc) ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hf.2.ne (unweighted_mono _ _ hr))) (by positivity)

end Curvature.Einstein.Tame
