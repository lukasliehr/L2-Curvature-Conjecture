import Curvature.Sharp.Fractional.Sequence
import Curvature.Sharp.SingleBlock
import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication on individual plane bands

For Theorem 23.23 preserve the full off-diagonal exponent for
summation. Apply both bounded operators to an arbitrary finite sum
before taking the limit over finite subsets of the natural numbers.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Sharp.Fractional
open Sobolev (L2Class Gradient HasWeakGradient)
open Sequence (ellTwo)
variable {s : ℝ} (C : Cutoff)

variable {m : X → ℂ} {g : X → Gradient 2 ℂ} {N j : ℕ}
    (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g)

def mulOp (hm : MemLp m ⊤ volume) : L2Class 2 ℂ →L[ℂ] L2Class 2 ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (hm.toLp m)

theorem mul_ae (u : L2Class 2 ℂ) : ⇑(mulOp hm u) =ᵐ[volume] fun x => m x * u x := by
  have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp m) u
  filter_upwards [he,hm.coeFn_toLp] with x hx h'
  exact hx.trans (by rw [h']; rfl)

def coeffs (s : ℝ) (u : L2Class 2 ℂ) (j : ℕ) :=
  ENNReal.ofReal (scale j ^ s) * ‖project C j u‖ₑ

def coeff (m : X → ℂ) (g : X → Gradient 2 ℂ) :=
  ENNReal.ofReal (kernelConstant 1 ^ 2) * (eLpNorm m ⊤ volume + eLpNorm g 2 volume)

include hm hg hw
theorem off_diagonal (hs : s ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N)
    {u : L2Class 2 ℂ} (hu : Localized N j u) (k : ℕ)
    {w : L2Class 2 ℂ} (he : ⇑w =ᵐ[volume] fun x => m x * u x) :
    ‖project C k w‖ₑ ≤ ENNReal.ofReal (kernelConstant N ^ 2) *
      (eLpNorm m ⊤ volume + eLpNorm g 2 volume) *
      ENNReal.ofReal ((2:ℝ)^(-s*|(k:ℝ)-(j:ℝ)|)) * ‖u‖ₑ := by
  refine (stationary C hN hm hg hw hu k he).trans ?_
  rw [mul_right_comm _ (ENNReal.ofReal _)]
  refine mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by nlinarith only [mul_le_mul_of_nonneg_right hs.2.le (abs_nonneg ((k:ℝ)-(j:ℝ)))])

theorem term (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 ℂ) (k j : ℕ) :
    ENNReal.ofReal (scale k ^ s) * ‖project C k (mulOp hm (project C j u))‖ₑ ≤
      coeff m g * (decay s ((k:ℤ)-j) * coeffs C s u j) := by
  have hh := stationary C (le_refl 1) hm hg hw (project_localized C j u) k (mul_ae hm _)
  let a := ENNReal.ofReal (scale k ^ s)
  let b := ENNReal.ofReal ((2:ℝ)^(-|(k:ℝ)-(j:ℝ)|))
  refine (mul_le_mul_right hh a).trans ?_
  calc
    _ = coeff m g * ((a*b)*‖project C j u‖ₑ) := by unfold coeff a b; ring
    _ ≤ _ := by
      unfold coeffs
      rw [← mul_assoc (decay s _)]
      exact mul_le_mul_right (mul_le_mul_left (weighted_decay hs k j) _) _

theorem finite_sum (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 ℂ) (k : ℕ) (J : Finset ℕ) :
    coeffs C s (mulOp hm (∑ j ∈ J, project C j u)) k ≤
      coeff m g * convolution (decay s) (extend (coeffs C s u)) k := by
  rw [coeffs,map_sum,map_sum]
  refine (mul_le_mul_right (enorm_sum_le _ _) _).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => term C hm hg hw hs u k j)).trans ?_
  rw [← Finset.mul_sum,convolution]
  apply mul_le_mul_right
  let f := fun l : ℤ => decay s ((k:ℤ)-l) * extend (coeffs C s u) l
  have h := (ENNReal.sum_le_tsum (f := fun i : ℕ => f i) J).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (Int.ofNat_injective) f)
  simpa only [f,extend_nat] using h

theorem output (hs : s ∈ Ioo (0:ℝ) 1) {u w : L2Class 2 ℂ}
    (h : HasSum (fun j => project C j u) u)
    (he : ⇑w =ᵐ[volume] fun x => m x * u x) :
    ellTwo (coeffs C s w) ≤
      coeff m g * ENNReal.ofReal (mass s) * ellTwo (coeffs C s u) := by
  have he' : w = mulOp hm u := Lp.ext (he.trans (mul_ae hm u).symm)
  subst w
  refine convolve hs fun k => ?_
  have ht := ((project C k).continuous.tendsto _).comp ((mulOp hm).continuous.tendsto u |>.comp h)
  have hc := (ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r := scale k ^ s))).continuousAt.tendsto.comp
    (continuous_enorm.continuousAt.tendsto.comp ht)
  exact le_of_tendsto hc (.of_forall fun J => finite_sum C hm hg hw hs u k J)

end Curvature.Sharp.Fractional
