import Curvature.Initial.Horizontal.FourierDerivative.Operator
import Curvature.Initial.PlanarHeat

/-!
# Resolvent and divergence in the horizontal Fourier scale

For `st:fd069-2:branch-energy`, use the exact symbols
2πi ξᵢ / (1 + 4π²|ξ|²). Every order acts on the same Fourier
classes. The order-three realization preserves the supplied C¹ paths.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open Parabolic (Multiplier lambda laplace shifted)
open Parabolic.Graph (Plane)
open Sobolev (Hs weight weight_pos symbol axis)
open ForcedStrip.Norms (Horizontal)
open Horizontal.FourierDerivative (derivative)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

abbrev Strong := Horizontal 3

def down (b : ℝ) (hb : b ≤ 3 := by norm_num) : Strong →L[ℂ] Horizontal b := Hs.lower hb

theorem down_le {b c : ℝ} (hb : b ≤ 3) (hc : c ≤ 3) (h : b ≤ c) (x : Strong) :
    ‖down b hb x‖ ≤ ‖down c hc x‖ := by
  have he := Hs.norm_lower_le h (down c hc x)
  rw [down,Hs.lower_trans] at he
  exact he

def kernel (i : Fin 2) (ξ : Plane) := symbol [axis i] ξ / (lambda ξ : ℂ)

theorem kernel_bound (i : Fin 2) (ξ : Plane) : ‖kernel i ξ‖ ≤ (weight ξ)⁻¹ := by
  have hh := (Horizontal.FourierDerivative.multiplier 1 i).bound ξ
  rw [show (1:ℝ)-(1-1) = 1 by norm_num,Real.rpow_one] at hh
  rw [kernel,norm_div,Complex.norm_real,Real.norm_of_nonneg (Parabolic.lambda_pos ξ).le,
    Parabolic.lambda_eq]
  exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq (by
    have := weight_pos ξ
    field_simp)

theorem kernel_multiplier (i : Fin 2) {s t : ℝ} (h : t ≤ s+1) :
    Multiplier s t (kernel i) := by
  refine ⟨(Sobolev.continuous_symbol _).measurable.div
    (Complex.measurable_ofReal.comp (by unfold Parabolic.lambda; fun_prop)),fun ξ => ?_⟩
  refine (kernel_bound i ξ).trans ?_
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (Sobolev.one_le_weight ξ) (by linarith)

def B (i : Fin 2) : Strong →L[ℂ] Strong :=
  (kernel_multiplier i (by norm_num : (3:ℝ) ≤ 3+1)).op ℂ

theorem B_frequency (i : Fin 2) (x : Strong) :
    (B i x).frequency =ᵐ[volume] fun ξ => kernel i ξ • x.frequency ξ :=
  (kernel_multiplier i (by norm_num : (3:ℝ) ≤ 3+1)).frequency x

theorem B_le (i : Fin 2) {b c : ℝ} (hb : b ≤ 3) (hc : c ≤ 3) (h : b ≤ c+1)
    (x : Strong) : ‖down b hb (B i x)‖ ≤ ‖down c hc x‖ := by
  have he : down b hb (B i x) = (kernel_multiplier i h).apply (down c hc x) := by
    apply Hs.frequency_ext
    refine ((Hs.frequency_lower hb _).trans (B_frequency i x)).trans ?_
    refine EventuallyEq.trans ?_ ((kernel_multiplier i h).frequency (down c hc x)).symm
    filter_upwards [Hs.frequency_lower hc x] with ξ hξ
    rw [down,hξ]
  rw [he]
  exact (kernel_multiplier i h).norm_apply_le _

abbrev base : ℝ := -1/2

def Δ : Strong →L[ℂ] Horizontal base :=
  (laplace base 2 ℂ).comp (down (base + 2) (by norm_num [base]))

def divPart (i : Fin 2) : Strong →L[ℂ] Horizontal base :=
  (Hs.lower (by norm_num [base] : base ≤ 3-1)).comp (derivative 3 i)

theorem shifted_B (i : Fin 2) (x : Strong) :
    down base (by norm_num [base]) (B i x) - Δ (B i x) = divPart i x := by
  have he := Parabolic.shifted_add base (down (base+2) (by norm_num [base]) (B i x))
  rw [down,Hs.lower_trans] at he
  change _ - laplace base 2 ℂ (down (base+2) (by norm_num [base]) (B i x)) = _
  rw [show down base (by norm_num [base]) (B i x) = _ from he.symm,down,add_sub_cancel_right]
  apply Hs.frequency_ext
  refine (Parabolic.shifted_frequency base _).trans (EventuallyEq.trans ?_
    ((Hs.frequency_lower (by norm_num [base] : base ≤ 3-1) _).trans
      (Horizontal.FourierDerivative.frequency 3 i x)).symm)
  filter_upwards [Hs.frequency_lower (by norm_num [base] : base + 2 ≤ 3) (B i x),
    B_frequency i x] with ξ hh hf
  rw [hh,hf,← Complex.coe_smul,smul_smul,kernel,mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (Parabolic.lambda_pos ξ).ne')]

end Curvature.Initial.BranchEnergy
