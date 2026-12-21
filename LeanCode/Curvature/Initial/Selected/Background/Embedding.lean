import Curvature.Sobolev.Homogeneous
import Curvature.Sobolev.Embedding
import Curvature.Sobolev.RealSobolev
import Curvature.Sequence.Holder

/-!
# Three-dimensional embeddings for real and complex arrays

For `st:initial-bounds:selected-phase:background` we retain
the interpolation powers, also at p = 2 and p = 6. The vector
Sobolev estimates are applied directly to the given array.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.Selected.Background
open Sobolev (L2Class Domain Hs S₃ embeddingConstant)

variable {E : Type*} [NormedAddCommGroup E] {p t : ℝ}

theorem interpolate (f : L2Class 3 E) (hp : 0 < p) (ht : t ∈ Icc (0:ℝ) 1)
    (he : 1/p = (1-t)/2 + t/6) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ eLpNorm f 2 volume ^ (1-t) *
      eLpNorm f 6 volume ^ t := by
  apply Sequence.interpolation (Lp.stronglyMeasurable f).norm.measurable ht
  have hh := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_add (div_nonneg (sub_nonneg.mpr ht.2) (by norm_num))
      (div_nonneg ht.1 (by norm_num)),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 6),
    one_div,ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at hh
  exact hh.symm

def exponent (p : ℝ) := 3/2 - 3/p

theorem exponent_spec (hp : p ∈ Icc (2:ℝ) 6) :
    exponent p ∈ Icc (0:ℝ) 1 ∧ 1/p = (1-exponent p)/2 + exponent p/6 := by
  have hp' : 0 < p := by linarith [hp.1]
  unfold exponent
  refine ⟨⟨sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp.1),?_⟩,?_⟩
  · have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) hp' hp.2
    linarith
  · ring

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
attribute [local instance] InnerProductSpace.complexToReal

omit [FiniteDimensional ℂ E] in
theorem h2_sup (u : Hs 2 3 E) :
    eLpNorm (Hs.physical (by norm_num) u) ⊤ volume ≤ embeddingConstant 3 2 * ‖u‖ₑ := by
  rw [← eLpNorm_congr_ae (Hs.representative_ae (by norm_num) u (by norm_num))]
  simpa only [ofReal_norm] using (Hs.representative_sup (by norm_num) u).2

theorem h1_six (u : Hs 1 3 E) :
    eLpNorm (Hs.physical zero_le_one u) 6 volume ≤ ENNReal.ofReal S₃ * ‖u‖ₑ := by
  obtain ⟨G,hG⟩ := Hs.exists_gradient u
  obtain ⟨_,hb,_⟩ := Sobolev.Homogeneous.h1_l6 ℂ (G := ⇑G)
    (Lp.memLp (Hs.physical zero_le_one u)) hG.2 (fun i => (Lp.memLp G).eval_piLp i)
  refine hb.trans (mul_le_mul_right ?_ _)
  rw [← Lp.enorm_def,enorm_le_iff_norm_le]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Hs.norm_one_sq hG]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem h1_p (hp : p ∈ Icc (2:ℝ) 6) (u : Hs 1 3 E) :
    eLpNorm (Hs.physical zero_le_one u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal S₃ ^ exponent p * ‖u‖ₑ := by
  obtain ⟨ht,he⟩ := exponent_spec hp
  have h₂ : eLpNorm (Hs.physical zero_le_one u) 2 volume ≤ ‖u‖ₑ := by
    rw [← Lp.enorm_def]
    exact enorm_le_iff_norm_le.mpr (Hs.physical_norm_le _ _)
  refine (interpolate _ (by linarith [hp.1]) ht he).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow h₂ (sub_nonneg.mpr ht.2))
      (ENNReal.rpow_le_rpow (h1_six u) ht.1)).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht.1,mul_left_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel,ENNReal.rpow_one]

theorem h1_mem (hp : p ∈ Icc (2:ℝ) 6) (u : Hs 1 3 E) :
    MemLp (Hs.physical zero_le_one u) (ENNReal.ofReal p) volume :=
  ⟨(Lp.memLp _).1,(h1_p hp u).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (exponent_spec hp).1.1 ENNReal.ofReal_ne_top) enorm_lt_top)⟩

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_h2_sup (u : Hs.realSpace 2 3 E) :
    eLpNorm (Hs.realPhysical (by norm_num) u) ⊤ volume ≤ embeddingConstant 3 2 * ‖u‖ₑ := by
  refine le_trans (le_of_eq (eLpNorm_congr_norm_ae ?_)) (h2_sup u.val)
  filter_upwards [Hs.realPhysical_embed (by norm_num) u] with x hx
  rw [← hx,LinearIsometry.norm_map]

theorem real_h1_p (hp : p ∈ Icc (2:ℝ) 6) (u : Hs.realSpace 1 3 E) :
    eLpNorm (Hs.realPhysical zero_le_one u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal S₃ ^ exponent p * ‖u‖ₑ := by
  refine le_trans (le_of_eq (eLpNorm_congr_norm_ae ?_)) (h1_p hp u.val)
  filter_upwards [Hs.realPhysical_embed zero_le_one u] with x hx
  rw [← hx,LinearIsometry.norm_map]

theorem real_h1_mem (hp : p ∈ Icc (2:ℝ) 6) (u : Hs.realSpace 1 3 E) :
    MemLp (Hs.realPhysical zero_le_one u) (ENNReal.ofReal p) volume :=
  ⟨(Lp.memLp _).1,(real_h1_p hp u).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (exponent_spec hp).1.1 ENNReal.ofReal_ne_top) enorm_lt_top)⟩

end Real
end Curvature.Initial.Selected.Background
