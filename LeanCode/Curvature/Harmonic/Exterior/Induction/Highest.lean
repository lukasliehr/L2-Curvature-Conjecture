import Curvature.Harmonic.Exterior.Induction.Errors
import Curvature.Harmonic.Exterior.Absorption

/-!
# Absorbing the top derivative at every order

For each compact cutoff the largest of the finitely many norms is
finite before absorption. A single square-root inequality covers
all n ≥ 2. Its constants do not depend on the outer cutoff radius.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Induction

open Calculus.ProductDerivative (Component Factor Field Word ordered)
open Weighted (exterior vol)
open RicciCoordinates (part)

variable {G J : Field} {n : ℕ} {r B H D : ℝ} {θ v : X → ℝ} {L : List (List Factor)}

theorem Lower.improve (h : Lower G J n r B) (hθ : Cutoff r θ) (hn : 2 ≤ n)
    (ha : ∀ x ∈ exterior r, ‖(G x)⁻¹ - 1‖ ≤ 1/2) (he : Equations G J n r D L v)
    {A : ℝ} (hA : 0 ≤ A) (hf : eLpNorm (θ * errors G J L D v) 2 volume ≤ ENNReal.ofReal A) :
    Highest G J n θ (absorptionConstant * B + 2 * A) := by
  have hB := h.one
  have hC := absorptionConstant_ge
  have hsub : exterior (r+1) ≤ exterior r := smaller (by linarith)
  intro c I hI
  cases c with
  | metric i j k =>
    match I with
    | [] => simp at hI; omega
    | [_] => simp at hI; omega
    | a::b::t =>
      have ht : t.length + 2 = n := hI
      let f : Factor := ⟨.metric i j k,t⟩
      have h₀ := h.two f (by change t.length + 1 ≤ n; omega)
      have h₁ (l : Fin 3) : eLpNorm (part l (f.value G J)) 2 (vol (exterior (r+1))) ≤
          ENNReal.ofReal B := h.two (f.prefix l) ht.le
      exact hθ.absorption (h.smooth f) (zero_le_one.trans hB) hA h₀ h₁
        (a := fun x => (G x)⁻¹) (fun _ hx => ha _ (hsub hx))
        (fun _ hx => he.metric i j k t ht _ (hsub hx)) hf a b
  | second j k =>
    refine (eLpNorm_mono ?_).trans (hf.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro x
      by_cases hx : x ∈ exterior (r+1)
      · rw [Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((he.second j k I hI x (hsub hx)).trans (le_abs_self _)) (abs_nonneg _)
      · have hz := image_eq_zero_of_notMem_tsupport (mt (@hθ.support x) hx)
        simp only [Pi.mul_apply,hz,zero_mul,le_refl]
    · nlinarith [mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hB)]

def topCost (B D : ℝ) (L : List (List Factor)) : ℝ :=
  (1 + absorptionConstant * B + 2 * errorCost B D L) ^ 2

private theorem close_bound {A C X : ℝ} (ha : 0 ≤ A) (hx : 0 ≤ X)
    (h : X ≤ A + 2 * (C * Real.sqrt (1 + X))) :
    X ≤ (1 + A + 2 * C) ^ 2 := by
  let s := Real.sqrt (1 + X)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have he : s^2 = 1 + X := Real.sq_sqrt (by linarith)
  have hh : s^2 ≤ (1 + A + 2 * C) * s := by
    change X ≤ A + 2 * (C * s) at h
    nlinarith [mul_le_mul_of_nonneg_left hs ha]
  have hb : s ≤ 1 + A + 2 * C := by
    rw [sq] at hh
    exact le_of_mul_le_mul_right hh (by linarith)
  exact (show X ≤ s^2 by linarith).trans (pow_le_pow_left₀ (by linarith) hb 2)

theorem highest_bound (h : Lower G J n r B) (hθ : Cutoff r θ) (hn : 2 ≤ n) (hd : 0 ≤ D)
    (hL : ∀ l ∈ L, (l.map Factor.degree).sum = n+1 ∧ 2 ≤ l.length)
    (ha : ∀ x ∈ exterior r, ‖(G x)⁻¹ - 1‖ ≤ 1/2) (he : Equations G J n r D L v)
    (hv : MemLp v 2 (vol (exterior r))) (hD : eLpNorm v 2 (vol (exterior r)) ≤ ENNReal.ofReal D) :
    Highest G J n θ (topCost B D L) := by
  obtain ⟨H,hH,hh,c,I,hI,hmax⟩ := maximum h hθ
  have hB := h.one
  have hC := absorptionConstant_ge
  have hE := errorCost_nonneg hB hd L
  have hf := h.cut_errors hθ hH hh hn hd hL hv hD
  have hi := h.improve hθ hn ha he (by positivity) hf c I hI
  rw [← hmax,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hi
  have hb : H ≤ topCost B D L := close_bound (by positivity) hH hi
  exact fun a J hj => (hh a J hj).trans (ENNReal.ofReal_le_ofReal hb)

end Curvature.Harmonic.ExteriorChart.Induction
