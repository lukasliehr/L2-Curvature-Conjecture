import Curvature.Parabolic.HeatInverse.Fourier
import Curvature.Parabolic.SmoothGraph.Spatial.Symbol
import Curvature.Parabolic.Continuation.ForcingFive.Definition

/-!
# The order-five Laplacian and the classical trace

For `sc:paracont:continuation`, use the same time-independent
Fourier multipliers at the three orders 5, 6 and 7. The trace
has the two diagonal spatial derivatives, with their actual signs.
-/

open Filter MeasureTheory
open scoped Real ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Sixth
open Sobolev (Hs axis)
open Graph (Plane)
open SmoothGraph.Spatial (firstSymbol symbol_sum)
open Translation (derivative derivative_value)
open Mixed (unitIndex)
local notation "rep" => Hs.realRepresentative

def down := realLower (show (5:ℝ) ≤ 6 by norm_num) 2 ℝ
def mid := realLower (show (6:ℝ) ≤ 7 by norm_num) 2 ℝ

def lap : H 7 →L[ℝ] H 5 :=
  (realLaplace 5 2 ℝ).comp (realLower (by norm_num : (5:ℝ)+2 ≤ 7) 2 ℝ)

private def modelAt {s t r : ℝ} (ht : t = s+1) (hr : r = s+2) :
    HeatInverse.Model (realLower (by linarith : s ≤ t) 2 ℝ)
      (realLower (by linarith : t ≤ r) 2 ℝ)
      (-((realLaplace s 2 ℝ).comp (realLower (by linarith : s+2 ≤ r) 2 ℝ))) := by
  subst t r
  have he : (realLaplace s 2 ℝ).comp (realLower le_rfl 2 ℝ) = realLaplace s 2 ℝ := by
    ext1 u
    rw [ContinuousLinearMap.comp_apply,realLower_self]
  rw [he]
  exact HeatInverse.realModel s 2

def model : HeatInverse.Model down mid (-lap) :=
  modelAt (s := 5) (t := 6) (r := 7) (by norm_num) (by norm_num)

private theorem deriv_frequency {s t : ℝ} (hst : s+1 ≤ t) (u : H t) (i : Fin 2) :
    (derivative s t hst i u).val.frequency =ᵐ[volume]
      fun ξ => firstSymbol i ξ • u.val.frequency ξ := by
  refine (realPartialOf_frequency (s := s) (unitIndex i)
    (by simpa [unitIndex] using hst) u).trans (.of_forall fun ξ => ?_)
  rw [Hs.derivativeFrequency,← Sobolev.symbol_coordinates,axis_directions]
  simp only [firstSymbol,Sobolev.symbol,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,axis,EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul]

private def diag (u : H 7) (i : Fin 2) :=
  derivative 5 6 (by norm_num) i (derivative 6 7 (by norm_num) i u)

private theorem diag_frequency (u : H 7) (i : Fin 2) :
    (diag u i).val.frequency =ᵐ[volume] fun ξ => firstSymbol i ξ ^ 2 • u.val.frequency ξ := by
  refine (deriv_frequency (s := 5) (by norm_num)
    (derivative 6 7 (by norm_num) i u) i).trans ?_
  filter_upwards [deriv_frequency (s := 6) (by norm_num) u i] with ξ h
  rw [h,sq,mul_smul]

theorem lap_eq (u : H 7) : lap u = diag u 0 + diag u 1 := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (realLaplace_frequency 5
    (realLower (by norm_num : (5:ℝ)+2 ≤ 7) 2 ℝ u)).trans
    (EventuallyEq.trans ?_ (Hs.frequency_add (diag u 0).val (diag u 1).val).symm)
  filter_upwards [realLower_frequency (by norm_num : (5:ℝ)+2 ≤ 7) u,
    diag_frequency u 0,diag_frequency u 1] with ξ hu h₀ h₁
  have h : firstSymbol 0 ξ ^ 2 + firstSymbol 1 ξ ^ 2 = (slow ξ : ℂ) := by
    have he := symbol_sum ξ
    rw [lambda_slow,Complex.ofReal_sub,Complex.ofReal_one] at he
    linear_combination -he
  rw [hu,Pi.add_apply,h₀,h₁,← add_smul,h,Complex.coe_smul]

theorem lap_value (u : H 7) (y : Plane) :
    rep (lap u) y = ∑ i : Fin 2, fderiv ℝ (fun x => fderiv ℝ (rep u) x (axis i)) y (axis i) := by
  have hh (i : Fin 2) : rep (diag u i) y =
      fderiv ℝ (fun x => fderiv ℝ (rep u) x (axis i)) y (axis i) := by
    have hd := funext (derivative_value (by norm_num : (1:ℝ) < 6)
      (by norm_num : (6:ℝ)+1 ≤ 7) i u)
    rw [diag,derivative_value (by norm_num),hd]
  rw [lap_eq,Fin.sum_univ_two,← hh,← hh]
  exact map_add (Translation.evaluate (by norm_num : (1:ℝ) < 5) y) _ _

end Curvature.Parabolic.Continuation.Sixth
