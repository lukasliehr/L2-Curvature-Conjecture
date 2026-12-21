import Curvature.Parabolic.Pointwise.Constructor

/-!
# Parameter derivatives of all time jets

At every pair of endpoints, differentiate the continuous-curve
increment identity by a parameter direction, then apply the
primitive theorem once more.
-/

open Set Filter MeasureTheory
open scoped Real Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic.Pointwise
open Sobolev (Domain Hs axis directional)
open CurveIntegral (extend)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a < b} {P : Set E}

namespace Family
variable (F : Family hab P) {p : E} {t : ℝ}


theorem derivative_at (hp : p ∈ P) (l j : ℕ) :
    HasFDerivAt (F.V l j) (fderiv ℝ (F.V l j) p) p :=
  ((F.smooth l j).differentiableOn (by simp) p hp).differentiableAt
    (F.open_set.mem_nhds hp) |>.hasFDerivAt

theorem derivative_eval (hp : p ∈ P) (l j : ℕ) (t : Icc a b) :
    HasFDerivAt (fun q => F.V l j q t)
      ((ContinuousMap.evalCLM ℝ (M := H (j:ℝ)) t).comp (fderiv ℝ (F.V l j) p)) p :=
  (ContinuousMap.evalCLM ℝ (M := H (j:ℝ)) t).hasFDerivAt.comp p (F.derivative_at hp l j)

def param (v : E) : Family hab P where
  open_set := F.open_set
  V l j p := fderiv ℝ (F.V l j) p v
  smooth l j := ((F.smooth l j).fderiv_of_isOpen F.open_set
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const
  common := by
    intro l i j h p hp t
    have ha := (orderMap h).hasFDerivAt.comp p (F.derivative_eval hp l j t)
    have hb := F.derivative_eval hp l i t
    have he := (F.open_set.eventually_mem hp).mono
      (fun q hq => (F.common l i j h q hq t).symm)
    exact DFunLike.congr_fun ((ha.congr_of_eventuallyEq he).unique hb) v
  deriv := by
    intro l j p hp t
    apply derivative_of_increment (hab := hab)
    intro r s
    have h₀ := (F.derivative_eval hp l j s).sub (F.derivative_eval hp l j r)
    have h₁ := (CurveIntegral.integralCLM hab.le r s).hasFDerivAt.comp p
      (F.derivative_at hp (l+1) j)
    have he := (F.open_set.eventually_mem hp).mono (fun q hq => (F.increment hq l j r s).symm)
    exact DFunLike.congr_fun ((h₀.congr_of_eventuallyEq he).unique h₁) v

def next : Family hab P where
  open_set := F.open_set
  V l := F.V (l+1)
  smooth l := F.smooth (l+1)
  common l := F.common (l+1)
  deriv l := F.deriv (l+1)

def partialAt (j : ℕ) (i : Fin 2) : H (↑(j+1:ℕ)) →L[ℝ] H j :=
  D1 j i ∘L realLower (by simp : (j:ℝ)+1 ≤ ↑(j+1:ℕ)) 2 ℝ

def spatial (i : Fin 2) : Family hab P where
  open_set := F.open_set
  V l j p := (partialAt j i).compLeftContinuous ℝ (Icc a b) (F.V l (j+1) p)
  smooth l j := ((partialAt j i).compLeftContinuous ℝ (Icc a b)).contDiff.comp_contDiffOn
    (F.smooth l (j+1))
  common := by
    intro l j k h p hp t
    change orderMap h (partialAt k i _) = partialAt j i _
    rw [partialAt,partialAt,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      orderMap,D1_lower,realLower_trans]
    have he := F.common l (j+1) (k+1) (Nat.succ_le_succ h) p hp t
    rw [← he,orderMap,realLower_trans]
  deriv := by
    intro l j p hp t
    exact (partialAt j i).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (F.deriv l (j+1) p hp t)

end Family
end Curvature.Parabolic.Pointwise
