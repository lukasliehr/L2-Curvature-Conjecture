import Curvature.Sharp.Fractional.Block
import Curvature.Sharp.EnvelopeSum
import Curvature.Sharp.ClassicalWeak
import Curvature.Sharp.Kernels.Input
import Curvature.Sharp.Setting.Overlap

/-!
# The localized product bound

Lemma `sc:sharp:product-envelope` (a). Either localized factor may
be used as the stationary multiplier. Taking the geometric mean of
the two bounds retains half of each off-diagonal exponent.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Sharp.ProductEnvelope
open Sobolev (L2Class classicalGradient HasWeakGradient)
open Fractional (mulOp mul_ae)

abbrev Plane := L2Class 2 ℂ

/-- The actual L¹ class of the product, including for nonlocalized inputs. -/
def multiply : Plane →L[ℂ] Plane →L[ℂ] L1Class ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1

theorem multiply_ae (v w : Plane) :
    ⇑(multiply v w) =ᵐ[volume] fun x => v x * w x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) v w

theorem multiply_comm (v w : Plane) : multiply v w = multiply w v :=
  Lp.ext ((multiply_ae v w).trans <| EventuallyEq.trans
    (.of_eq (funext fun x => mul_comm (v x) (w x))) (multiply_ae w v).symm)

def constant (N : ℕ) := 2 * kernelConstant N ^ 3

theorem constant_pos (N : ℕ) : 0 < constant N := by
  have := kernelConstant_pos N
  unfold constant
  positivity

theorem constant_one_le (N : ℕ) : 1 ≤ constant N :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ ((one_le_scale _).trans (scale_le_kernelConstant N)))

variable (C : Cutoff) {N l m : ℕ} {v w : Plane}

theorem one_sided (hN : 1 ≤ N) (hv : Localized N l v) (hw : Localized N m w) (k : ℕ) :
    ‖block C k (l1 ℂ (multiply v w))‖ₑ ≤
      ENNReal.ofReal (constant N) * ENNReal.ofReal ((2:ℝ) ^ (-|(k:ℝ)-m|)) *
        ENNReal.ofReal (scale l) * ‖v‖ₑ * ‖w‖ₑ := by
  have hm : MemLp v ⊤ volume := ⟨(Lp.memLp v).1,hv.infty.trans_lt ENNReal.ofReal_lt_top⟩
  have hg : MemLp (classicalGradient (rep v)) 2 volume :=
    (Lp.memLp _).ae_eq hv.gradient_ae.symm
  have hp (i) := classical_weak (Ω := ⊤) (hv.rep_smooth.of_le (by simp)).contDiffOn i
  have hd : HasWeakGradient ⊤ (rep v) (classicalGradient (rep v)) := ⟨(hp 0).source,hp⟩
  have he := mul_ae hm w
  rw [l1_eq_l2 ((multiply_ae v w).trans he.symm),block_l2_input]
  refine (stationary C hN hm hg (gradient_congr hd hv.rep_ae .rfl) hw k he).trans ?_
  refine (mul_le_mul_left (mul_le_mul_right (add_le_add hv.infty hv.gradient_bound) _) _).trans_eq ?_
  have hK := (kernelConstant_pos N).le
  have hl := (scale_pos l).le
  rw [constant,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow hK,ENNReal.ofReal_pow hK,ENNReal.ofReal_mul (mul_nonneg hK hl),
    ENNReal.ofReal_mul hK,ofReal_norm]
  ring

theorem envelope_sq (k l : ℕ) :
    envelopeKernel ((k:ℤ)-l) ^ 2 = ENNReal.ofReal ((2:ℝ)^(-|(k:ℝ)-l|)) := by
  rw [envelopeKernel_apply,← ENNReal.ofReal_pow (by positivity),sq,
    ← Real.rpow_add (by norm_num),add_halves]
  push_cast
  rfl

theorem scale_half_sq (l : ℕ) :
    ENNReal.ofReal (scale l ^ (1/2:ℝ)) ^ 2 = ENNReal.ofReal (scale l) := by
  rw [← Real.sqrt_eq_rpow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (scale_pos _).le]

theorem localized (hN : 1 ≤ N) (hv : Localized N l v) (hw : Localized N m w) (k : ℕ) :
    ‖block C k (l1 ℂ (multiply v w))‖ₑ ≤
      ENNReal.ofReal (constant N) * envelopeKernel ((k:ℤ)-l) * envelopeKernel ((k:ℤ)-m) *
        (ENNReal.ofReal (scale l ^ (1/2:ℝ)) * ‖v‖ₑ) *
        (ENNReal.ofReal (scale m ^ (1/2:ℝ)) * ‖w‖ₑ) := by
  have h := one_sided C hN hw hv k
  rw [multiply_comm] at h
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,sq]
  refine (mul_le_mul' (one_sided C hN hv hw k) h).trans_eq ?_
  simp only [mul_pow,envelope_sq,scale_half_sq]
  ring

theorem localized_project (hN : 1 ≤ N) (hv : Localized N l v) (hw : Localized N m w)
    (k : ℕ) {u : Plane} (he : ⇑u =ᵐ[volume] fun x => v x * w x) :
    ‖project C k u‖ₑ ≤
      ENNReal.ofReal (constant N) * envelopeKernel ((k:ℤ)-l) * envelopeKernel ((k:ℤ)-m) *
        (ENNReal.ofReal (scale l ^ (1/2:ℝ)) * ‖v‖ₑ) *
        (ENNReal.ofReal (scale m ^ (1/2:ℝ)) * ‖w‖ₑ) := by
  rw [← block_l2_input,← l1_eq_l2 ((multiply_ae v w).trans he.symm)]
  exact localized C hN hv hw k

end Curvature.Sharp.ProductEnvelope
