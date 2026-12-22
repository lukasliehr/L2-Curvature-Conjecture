import Curvature.Optical.CutTrace.Products
import Curvature.Optical.CutTrace.Increment

/-!
# Time integrals of positive half-order products

The integrated majorants are ordinary scalar integrable functions.
Their almost-everywhere bounds suffice for the increment of a smooth
field at every time. The constants for products are independent of
the positive duration of the slab.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.ProductEnvelope (cost cost_pos)

variable {s B D K : ℝ} {f g : ℝ × X → ℝ}

def Integrated (s : ℝ) (f : ℝ × X → ℝ) (B : ℝ) : Prop :=
  ∃ M : ℝ → ℝ, (∀ t, 0 ≤ M t) ∧ Integrable M (time s) ∧ (∫ t, M t ∂time s) ≤ B ∧
    ∀ᵐ t ∂time s, Weak (1/2) (fun x => f (t,x)) (M t)

namespace Integrated

theorem add (h : Integrated s f B) (k : Integrated s g D) :
    Integrated s (fun z => f z + g z) (B+D) := by
  obtain ⟨M,hm,hM,h₁,ha⟩ := h
  obtain ⟨N,hn,hN,h₂,hb⟩ := k
  refine ⟨fun t => M t + N t,fun t => add_nonneg (hm t) (hn t),hM.add hN,?_,?_⟩
  · rw [integral_add hM hN]
    exact add_le_add h₁ h₂
  · filter_upwards [ha,hb] with t ht hu using ht.add hu

theorem neg (h : Integrated s f B) : Integrated s (fun z => -f z) B := by
  obtain ⟨M,hm,hM,h₁,ha⟩ := h
  exact ⟨M,hm,hM,h₁,ha.mono fun _ h => h.neg⟩

theorem sub (h : Integrated s f B) (k : Integrated s g D) :
    Integrated s (fun z => f z - g z) (B+D) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum₂ {F : Fin 2 → ℝ × X → ℝ} (h : ∀ i, Integrated s (F i) B) :
    Integrated s (fun z => ∑ i, F i z) (2 * B) := by
  simpa only [Fin.sum_univ_two,two_mul] using (h 0).add (h 1)

theorem coeff (h : Integrated s f B) (hk : 0 ≤ K)
    (hc : ∀ t ∈ Icc 0 s, Coefficient (fun x => g (t,x)) K) :
    Integrated s (fun z => g z * f z) (multiplierCost K * B) := by
  obtain ⟨M,hm,hM,h₁,ha⟩ := h
  have hn := multiplierCost_nonneg hk
  refine ⟨fun t => multiplierCost K * M t,fun t => mul_nonneg hn (hm t),hM.const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h₁ hn
  · filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t ht hu using
      ht.coeff (hc t hu) (.inl rfl)

theorem product (h : Controlled s f B) (k : Controlled s g D)
    (hs : 0 < s) (hf : ContinuousOn f (Icc 0 s ×ˢ univ))
    (hg : ContinuousOn g (Icc 0 s ×ˢ univ)) :
    Integrated s (fun z => f z * g z) (cost * B * D) := by
  obtain ⟨M,hm,hM,h₁,ha⟩ := h.bulk
  obtain ⟨N,hn,hN,h₂,hb⟩ := k.bulk
  have hi : Integrable (fun t => M t * N t) (time s) := hM.integrable_mul hN
  have hB := (h.half 0 (left_mem_Icc.mpr hs.le)).nonneg
  have hc : (∫ t, M t * N t ∂time s) ≤ B * D := by
    have hh := (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hN.1 hM.1).trans
      (mul_le_mul' h₁ h₂)
    rw [← ENNReal.ofReal_mul hB,eLpNorm_one_eq_lintegral_enorm] at hh
    refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh) |>.trans ?_
    · change _ = (∫⁻ x, ‖M x * N x‖ₑ ∂time s).toReal
      rw [← integral_norm_eq_lintegral_enorm hi.1]
      exact integral_congr_ae (Eventually.of_forall fun t => (Real.norm_of_nonneg
        (mul_nonneg (hm t) (hn t))).symm)
    · rw [ENNReal.toReal_ofReal (mul_nonneg hB (k.half 0 (left_mem_Icc.mpr hs.le)).nonneg)]
  refine ⟨fun t => cost * (M t * N t),fun t => mul_nonneg cost_pos.le
    (mul_nonneg (hm t) (hn t)),hi.const_mul _,?_,?_⟩
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc cost_pos.le
  · filter_upwards [ha,hb,ae_restrict_mem measurableSet_Icc] with t ht hu hw
    rw [← mul_assoc]
    exact Weak.of_positive ((slice_continuous hf hw).mul (slice_continuous hg hw)) (ht.product hu)

theorem increment {t : ℝ} (h : Integrated s g B)
    (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) (hg : ContinuousOn g (Icc 0 s ×ˢ univ))
    (hd : ∀ r ∈ Icc 0 s, ∀ x, HasDerivWithinAt (fun u => f (u,x)) (g (r,x)) (Icc 0 s) r)
    (ht : t ∈ Icc 0 s) :
    Weak (1/2) (fun x => f (t,x) - f (0,x)) B := by
  obtain ⟨M,hm,hM,h₁,ha⟩ := h
  exact weak_increment hf hg hd hM hm ha h₁ ht

end Integrated
end Curvature.Optical.CutTrace
