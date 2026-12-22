import Curvature.Initial.BranchEnergy.Absorb

/-!
# The classical equation on a horizontal slice

The horizontal Laplacian is identified with the sum of the two
classical second derivatives using the Fourier symbol on the
given representatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open Sobolev (Hs symbol axis)
open Parabolic.Graph (Plane)
open ForcedStrip.Norms (Horizontal Represents)
open Horizontal.FourierDerivative (derivative part)
open PlanarMultipliers (Field)
open BranchProducts (derivative_rep part_smooth)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

theorem rep_sum {f : Fin 2 → Field} {b : ℝ} {u : Fin 2 → Horizontal b}
    (h : ∀ i, Represents (f i) (u i)) :
    Represents (fun y => ∑ i, f i y) (∑ i, u i) := by
  simpa only [one_mul,one_smul] using Represents.sum h (fun _ => 1)

theorem rep_add {f g : Field} {b : ℝ} {u v : Horizontal b}
    (h : Represents f u) (k : Represents g v) : Represents (f+g) (u+v) := by
  have hh (i : Fin 2) : Represents (![f,g] i) (![u,v] i) := by
    fin_cases i
    · exact h
    · exact k
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using! rep_sum hh

theorem rep_sub {f g : Field} {b : ℝ} {u v : Horizontal b}
    (h : Represents f u) (k : Represents g v) : Represents (f-g) (u-v) := by
  have hh (i : Fin 2) : Represents (![f,g] i) (![u,v] i) := by
    fin_cases i
    · exact h
    · exact k
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,one_smul,
    neg_mul,neg_smul,← sub_eq_add_neg] using! Represents.sum hh ![1,-1]

theorem rep_zero {f : Field} {u : Strong} (h : Represents f u) (hz : ∀ y, f y = 0) : u = 0 := by
  apply Hs.physical_injective (by norm_num : (0:ℝ) ≤ 3)
  rw [map_zero]
  apply Lp.ext
  exact (PlanarMultipliers.physical (by norm_num) h).trans
    ((EventuallyEq.of_eq (funext hz)).trans (Lp.coeFn_zero _ _ _).symm)

theorem divPart_rep (i : Fin 2) {f : Field} {u : Strong} (h : Represents f u)
    (hs : ContDiff ℝ ∞ f) : Represents (part i f) (divPart i u) :=
  (derivative_rep i h hs).lower (by norm_num [base])

variable {b : ℝ}

def secondPart (i : Fin 2) (u : Horizontal (b+2)) : Horizontal b :=
  Hs.lower (by linarith : b ≤ b+2-1-1) (derivative (b+2-1) i (derivative (b+2) i u))

theorem secondPart_frequency (i : Fin 2) (u : Horizontal (b+2)) :
    (secondPart i u).frequency =ᵐ[volume] fun ξ => (symbol [axis i] ξ)^2 * u.frequency ξ := by
  refine (Hs.frequency_lower _ _).trans ?_
  filter_upwards [Horizontal.FourierDerivative.frequency (b+2-1) i (derivative (b+2) i u),
    Horizontal.FourierDerivative.frequency (b+2) i u] with ξ h₁ h₂
  rw [h₁,h₂,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem symbol_sum (ξ : Plane) :
    (symbol [axis 0] ξ)^2 + (symbol [axis 1] ξ)^2 = (Parabolic.slow ξ : ℂ) := by
  simp only [symbol,List.map_singleton,List.prod_singleton,axis,
    EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul,Parabolic.slow,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_ofNat,mul_pow,Complex.I_sq]
  ring

theorem laplace_eq (u : Horizontal (b+2)) : Parabolic.laplace b 2 ℂ u = ∑ i, secondPart i u := by
  rw [Fin.sum_univ_two]
  apply Hs.frequency_ext
  refine (Parabolic.laplace_frequency b u).trans
    (EventuallyEq.trans ?_ (Hs.frequency_add _ _).symm)
  filter_upwards [secondPart_frequency 0 u,secondPart_frequency 1 u] with ξ h₂ h₃
  rw [Pi.add_apply,h₂,h₃,Complex.real_smul,← add_mul,symbol_sum]

theorem laplace_rep {f : Field} {u : Horizontal (b+2)} (h : Represents f u)
    (hs : ContDiff ℝ ∞ f) :
    Represents (fun y => ∑ i, part i (part i f) y) (Parabolic.laplace b 2 ℂ u) := by
  rw [laplace_eq]
  exact rep_sum fun i => (derivative_rep i (derivative_rep i h hs) (part_smooth i hs)).lower
    (by linarith)

theorem equation {p q g : Field} {F W : Fin 2 → Field}
    {P Q G : Strong} {v w : Fin 2 → Strong}
    (hp : Represents p P) (hq : Represents q Q) (hg : Represents g G)
    (hf : ∀ i, Represents (F i) (v i)) (hw : ∀ i, Represents (W i) (w i))
    (sp : ContDiff ℝ ∞ p) (sf : ∀ i, ContDiff ℝ ∞ (F i)) (sw : ∀ i, ContDiff ℝ ∞ (W i))
    (he : ∀ y, q y - ∑ i, part i (part i p) y = (∑ i, part i (W i + F i) y) + g y) :
    negHalf Q - Δ P = (∑ i, divPart i (w i + v i)) + negHalf G := by
  have hl := rep_sub (hq.lower (by norm_num [base] : base ≤ 3)) (laplace_rep (b := base) (hp.lower (by norm_num [base] : base+2 ≤ 3)) sp)
  have hr := rep_add (rep_sum (f := fun i => part i (W i + F i))
    (fun i => divPart_rep i (rep_add (hw i) (hf i)) ((sw i).add (sf i))))
      (hg.lower (by norm_num [base] : base ≤ 3))
  rw [show q - (fun y => ∑ i, part i (part i p) y) =
    (fun y => ∑ i, part i (W i + F i) y) + g from funext he] at hl
  exact hl.unique hr

end Curvature.Initial.BranchEnergy
