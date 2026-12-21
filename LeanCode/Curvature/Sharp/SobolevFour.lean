import Curvature.Sobolev.Homogeneous
import Curvature.Sobolev.RealSobolev

/-!
# The fourth norm in dimension three

Lemma `st:fm084-1:sobolev-four`. Interpolating between the physical
second and sixth norms gives the precise power of the three-dimensional
Sobolev constant, with the same bound on real and complex targets.
-/

open Filter MeasureTheory
open scoped ENNReal Real
noncomputable section

namespace Curvature.Sharp.SobolevFour
open Sobolev (Domain L2Class Hs S₃ S₃_pos)

def constant : ℝ := S₃ ^ (3/4:ℝ)

theorem constant_pos : 0 < constant := Real.rpow_pos_of_pos S₃_pos _

theorem constant_four : ENNReal.ofReal constant ^ 4 = ENNReal.ofReal S₃ ^ 3 := by
  rw [← ENNReal.ofReal_pow constant_pos.le,← ENNReal.ofReal_pow S₃_pos.le,constant,
    ← Real.rpow_mul_natCast S₃_pos.le,show (3/4:ℝ) * (4:ℕ) = (↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

variable {E : Type*} [NormedAddCommGroup E]

private theorem power {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞) (f : Domain 3 → E) :
    eLpNorm (fun x => ‖f x‖ ^ n) p volume =
      eLpNorm f (p*n) volume ^ n := by
  simpa only [Real.rpow_natCast,ENNReal.rpow_natCast,ENNReal.ofReal_natCast] using
    eLpNorm_norm_rpow (p := p) (μ := volume) f (Nat.cast_pos.mpr hn)

theorem interpolate {f : Domain 3 → E} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 volume ^ 4 ≤ eLpNorm f 2 volume * eLpNorm f 6 volume ^ 3 := by
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (hf.norm.pow (3:ℕ)) hf.norm
  have he : (fun x => ‖f x‖) • (fun x => ‖f x‖ ^ 3) = (fun x => ‖f x‖ ^ 4) :=
    funext fun _ => (pow_succ' _ 3).symm
  rw [show (fun x => ‖f x‖) ^ (3:ℕ) = fun x => ‖f x‖ ^ 3 from rfl,he,power (by decide : 0 < 4),power (by decide : 0 < 3),eLpNorm_norm] at hh
  norm_num at hh
  exact hh

section Complex
variable [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

attribute [local instance] InnerProductSpace.complexToReal

theorem bound (f : Hs 1 3 E) :
    eLpNorm ⇑(Hs.physical zero_le_one f) 4 volume ≤ ENNReal.ofReal constant * ‖f‖ₑ := by
  let v := Hs.physical zero_le_one f
  obtain ⟨G,hG⟩ := Hs.exists_gradient f
  obtain ⟨_,h₆,_⟩ := Sobolev.Homogeneous.h1_l6 ℂ (G := ⇑G) (Lp.memLp v)
    hG.2 (fun i => (Lp.memLp G).eval_piLp i)
  have he : eLpNorm v 2 volume ≤ ‖f‖ₑ := by
    rw [← Lp.enorm_def]
    exact enorm_le_iff_norm_le.mpr (Hs.physical_norm_le _ _)
  have hg : eLpNorm G 2 volume ≤ ‖f‖ₑ := by
    rw [← Lp.enorm_def,enorm_le_iff_norm_le]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.norm_one_sq hG]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hi := h₆.trans (mul_le_mul_right hg _)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4:ℕ) ≠ 0)).mp
  refine (interpolate (Lp.memLp v).1).trans ((mul_le_mul' he
    (pow_le_pow_left₀ zero_le hi 3)).trans_eq ?_)
  rw [mul_pow,mul_pow,constant_four]
  ring

theorem mem (f : Hs 1 3 E) : MemLp ⇑(Hs.physical zero_le_one f) 4 volume :=
  ⟨(Lp.memLp _).1,(bound f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_bound (f : Hs.realSpace 1 3 E) :
    eLpNorm ⇑(Hs.realPhysical zero_le_one f) 4 volume ≤ ENNReal.ofReal constant * ‖f‖ₑ := by
  refine le_trans (le_of_eq (eLpNorm_congr_norm_ae ?_)) (bound f.val)
  filter_upwards [Hs.realPhysical_embed zero_le_one f] with x hx
  rw [← hx,LinearIsometry.norm_map]

theorem real_mem (f : Hs.realSpace 1 3 E) : MemLp ⇑(Hs.realPhysical zero_le_one f) 4 volume :=
  ⟨(Lp.memLp _).1,(real_bound f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩

end Real
end Curvature.Sharp.SobolevFour
