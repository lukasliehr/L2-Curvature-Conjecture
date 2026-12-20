import Curvature.Sobolev.Ball.Extension
import Curvature.Sobolev.Homogeneous
import Curvature.Weighted.Holder

/-!
# The supremum and low-order Lebesgue estimates on a ball

Part (a) of `st:fourier:ball-sobolev`. The real Hilbert space proof
also applies to complex data by restriction of scalars.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sobolev.Ball

open Curvature.Extension.Ball.Density

variable {E : Type*} [NormedAddCommGroup E]
    {f : X → E} {G : X → Gradient 3 E} {T : X → Hessian 3 E}
    {R : ℝ} {c : X}

theorem M₀_pos : 0 < M₀ := χ.bound_pos (by norm_num : (0 : ℝ) < 1) 0 2

theorem A_pos (hr : 0 < R) : 0 < A R :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (χ.bound_pos hr 2 2)

theorem B_pos (hr : 0 < R) : 0 < B R :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (χ.bound_pos hr 1 2)

private theorem half_power (μ : Measure X) (p : ℝ) (u : X → ℝ≥0∞) :
    Weighted.size μ (p / (1/2)) (fun x => u x ^ (1/2 : ℝ)) =
      Weighted.size μ p u ^ (1/2 : ℝ) := by
  simp only [Weighted.size, ← ENNReal.rpow_mul]
  rw [show (1:ℝ)/2 * (p / (1/2)) = p by ring,
    show (1:ℝ) / (p / (1/2)) = 1 / p * (1/2) by ring]

private theorem three_of_six {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ (1/2:ℝ) * eLpNorm f 6 μ ^ (1/2:ℝ) := by
  have ht := Weighted.size_product_le (μ := μ) (r := 3) (p := 2 / (1/2)) (q := 6 / (1/2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hf.enorm.pow_const (1/2:ℝ)) (hf.enorm.pow_const (1/2:ℝ))
  rw [half_power, half_power, Weighted.size_enorm _ (by norm_num),
    Weighted.size_enorm _ (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at ht
  have he (x : X) : ‖f x‖ₑ ^ (1/2:ℝ) * ‖f x‖ₑ ^ (1/2:ℝ) = ‖f x‖ₑ := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hh := Weighted.size_enorm μ (by norm_num : (0:ℝ) < 3) f
  rw [ENNReal.ofReal_ofNat] at hh
  rw [← hh]
  simpa only [Weighted.size, Pi.mul_apply, he] using ht

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem extend_ae (c : X) (R : ℝ) (f : X → E) :
    χ.extend c R f =ᵐ[volume.restrict (ball c R)] f :=
  (ae_restrict_iff' measurableSet_ball).mpr (.of_forall fun _ hx => χ.agrees c R f (ball_subset_closedBall hx))

theorem extend_two (hr : 0 < R) (h : OrderedData (region c R) 2 2 f G T) :
    ∃ G' T', OrderedData ⊤ 2 2 (χ.extend c R f) G' T' ∧
      ∃ u : Hs.realSpace 2 3 E,
        ⇑(Hs.realPhysical (by norm_num) u) =ᵐ[volume] χ.extend c R f ∧
        ‖u‖ ≤ A R * Q (region c R) 2 f G T := by
  obtain ⟨G',T',hh,he⟩ := extend_Q hr h le_rfl
  obtain ⟨u,hu,hb⟩ := class_two hh
  refine ⟨G',T',hh,u,hu,hb.trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (sum_le_Q_two h) (χ.bound_pos hr 2 2).le))
      (Real.sqrt_nonneg _)).trans_eq ?_)⟩
  rw [A, show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  change Real.sqrt 2 * (χ.M₂ R 2 * _) = _
  ring

theorem continuous_representative (hr : 0 < R) (h : OrderedData (region c R) 2 2 f G T) :
    ∃ v : X → E, Continuous v ∧ v =ᵐ[volume.restrict (ball c R)] f ∧
      ∀ x, ‖v x‖ ≤ (embeddingConstant 3 2).toReal * A R * Q (region c R) 2 f G T := by
  obtain ⟨_,_,_,u,hu,hb⟩ := extend_two hr h
  have ht : (3:ℕ) / (2:ℝ) < 2 := by norm_num
  refine ⟨_, Hs.realRepresentative_continuous ht u,
    Filter.EventuallyEq.trans (ae_restrict_of_ae ((Hs.realRepresentative_ae ht u _).trans hu)) (extend_ae c R f), ?_⟩
  intro x
  rw [mul_assoc]
  exact (Hs.realRepresentative_bound ht u x).trans
    (mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg)

theorem six (hr : 0 < R) (h : OrderedData (region c R) 1 2 f G T) :
    MemLp f 6 (volume.restrict (ball c R)) ∧
      eLpNorm f 6 (volume.restrict (ball c R)) ≤
        ENNReal.ofReal (S₃ * B R * Q (region c R) 1 f G T) := by
  obtain ⟨G',T',hh,he⟩ := extend_Q hr h (by decide)
  have he' : size ⊤ G' ≤ B R * Q (region c R) 1 f G T := by
    refine (gradient_le_Q le_rfl).trans (he.trans ((mul_le_mul_of_nonneg_left
      (sum_le_Q_one h) (χ.bound_pos hr 1 2).le).trans_eq ?_))
    change χ.M₁ R 2 * _ = _
    rw [B]; ring
  have hv : volume.restrict ((⊤ : Region) : Set X) = volume := by simp
  have hv' : MemLp (χ.extend c R f) 2 := hv ▸ hh.value
  have hg : MemLp G' 2 := hv ▸ hh.first
  obtain ⟨h₆,hb,_⟩ := Homogeneous.h1_l6 (G := G') ℝ hv' (hh.gradient le_rfl).2
    (fun j => hg.eval_piLp j)
  refine ⟨(h₆.restrict _).ae_eq (extend_ae c R f), ?_⟩
  rw [← eLpNorm_congr_ae (extend_ae c R f), mul_assoc,
    ENNReal.ofReal_mul S₃_pos.le]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb.trans ?_)
  rw [size_top] at he'
  have ht := ENNReal.ofReal_le_ofReal he'
  rw [ENNReal.ofReal_toReal hg.2.ne] at ht
  exact mul_le_mul_right ht _

theorem three (hr : 0 < R) (h : OrderedData (region c R) 1 2 f G T) :
    MemLp f 3 (volume.restrict (ball c R)) ∧
      eLpNorm f 3 (volume.restrict (ball c R)) ≤
        ENNReal.ofReal (Real.sqrt (S₃ * B R) * Q (region c R) 1 f G T) := by
  let L := Q (region c R) 1 f G T
  have hL : 0 ≤ L := Q_nonneg _ _ _ _ _
  have h₂ : eLpNorm f 2 (volume.restrict (ball c R)) ≤ ENNReal.ofReal L := by
    have hh := ENNReal.ofReal_le_ofReal (show size (region c R) f ≤ L from size_le_Q)
    rw [size, ENNReal.ofReal_toReal h.value.2.ne] at hh
    exact hh
  have h₆ := (six hr h).2
  have hs := mul_pos S₃_pos (B_pos hr)
  suffices eLpNorm f 3 (volume.restrict (ball c R)) ≤ ENNReal.ofReal (Real.sqrt (S₃ * B R) * L) from
    ⟨⟨h.value.1, this.trans_lt ENNReal.ofReal_lt_top⟩, this⟩
  refine (three_of_six h.value.1).trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num))
    (ENNReal.rpow_le_rpow h₆ (by norm_num))).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg hL (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hs.le hL) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hs.le hL, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
  rw [mul_left_comm, Real.mul_self_sqrt hL]

end Curvature.Sobolev.Ball
