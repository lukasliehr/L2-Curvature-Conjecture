import Curvature.Harmonic.Exterior.Orders.System
import Curvature.Harmonic.Exterior.Induction
import Curvature.Harmonic.Exterior.Initial
import Curvature.Harmonic.Exterior.Decay

/-!
# Uniform induction and the annular constant

The auxiliary radius depends only on the ellipticity, radii, order
and low norm. The constants for the analytic system are quantified
over scalar fields on Euclidean space, before any manifold or chart.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Orders

open Calculus.ProductDerivative (Index Field Word Component Factor Term Expression Data
  HasExpansion coefficient step ordered total)
open RicciCoordinates (Mat part axis grad)


open Weighted (MemSobolev exterior vol)
open Extension.Ball.Density (D₁)
open LimitNotation (cSize)

def T (q : ℕ) (R r Λ M : ℝ) : ℝ := firstRadius R r Λ M + 2*((q-1:ℕ):ℝ)

variable {n q : ℕ} {r R Λ M p : ℝ}

theorem T_ge_one (q : ℕ) (R r Λ M : ℝ) : 1 ≤ T q R r Λ M :=
  (firstRadius_ge_one _ _ _ _).trans (le_add_of_nonneg_right (by positivity))

theorem T_le (q : ℕ) (hr : 0 < r) (hR : r < R) (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) :
    R ≤ T q R r Λ M :=
  (firstRadius_ge hr hR hΛ hm).trans (le_add_of_nonneg_right (by positivity))

theorem T_succ (hn : 1 ≤ n) (R r Λ M : ℝ) :
    T (n+1) R r Λ M = T n R r Λ M + 2 := by
  simp only [T,Nat.add_sub_cancel]
  rw [Nat.cast_sub hn,Nat.cast_one]
  ring

structure Input (G J : Field) (q : ℕ) (R r Λ M p : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ G (exterior r)
  second : ContDiffOn ℝ ∞ J (exterior r)
  initial : Control G J 1 (firstRadius R r Λ M) (Real.sqrt 2 * M)
  tail : ∀ x ∈ exterior (firstRadius R r Λ M), ‖(G x)⁻¹ - 1‖ ≤ 1/2
  system : System G J q r (Real.sqrt 3 * Λ) (sourceBound q Λ p)

theorem tail (hr : 0 < r) (hR : r < R) (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) (p : ℝ)
    (hn : 1 ≤ n) (hnq : n ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ G J, Input G J q R r Λ M p → Control G J n (T n R r Λ M) C := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨1 + Real.sqrt 2 * M,by positivity,fun G J h => ?_⟩
    rw [show T 1 R r Λ M = firstRadius R r Λ M by simp [T]]
    exact fun a I hi => (h.initial a I hi).trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left zero_le_one))
  | succ n hn ih =>
    obtain ⟨C,hC,hc⟩ := ih (by omega)
    have h₀ : 2 ≤ n+1 := by omega
    obtain ⟨L,B,_,hl,hb⟩ := error_majorized h₀
      (show 0 ≤ Real.sqrt 3 * Λ by have := zero_lt_one.trans_le hΛ; positivity)
    let D := max C (max B (sourceBound q Λ p))
    have h₁ : C ≤ D := le_max_left _ _
    have h₂ : B ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : sourceBound q Λ p ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    let t := T n R r Λ M
    have ht : r < t := hR.trans_le (T_le n hr hR hΛ hm)
    have hs : (exterior t : Set X) ⊆ exterior r := fun _ hx => ht.trans hx
    obtain ⟨K,hK,hstep⟩ := induction_step h₀ (T_ge_one n R r Λ M) (hC.trans_le h₁) hl
    refine ⟨K,hK,fun G J h => ?_⟩
    obtain ⟨v,hv,hv',he⟩ := h.system (n+1) h₀ hnq t ht L B hb
    rw [T_succ hn]
    refine hstep G J v (h.smooth.mono hs) (h.second.mono hs) ?_ ?_ (he D h₂) hv
      (hv'.trans (ENNReal.ofReal_le_ofReal h₃))
    · exact fun _ hx => h.tail _ ((show firstRadius R r Λ M ≤ t from le_add_of_nonneg_right (by positivity)).trans_lt hx)
    · exact fun a I hi => (hc G J h a I hi).trans (ENNReal.ofReal_le_ofReal h₁)

def annularSize (G J : Field) (q : ℕ) (R t : ℝ) : ℝ≥0∞ :=
  1 + cSize (annulus R t) (q+1) G + cSize (annulus R t) q J

def Uniform (q : ℕ) (R r Λ M p B : ℝ) : Prop :=
  ∀ G J, Input G J q R r Λ M p →
    MemSobolev (exterior R) q (D₁ G) ∧ MemSobolev (exterior R) q J ∧
      hnorm (exterior R) q (D₁ G) + hnorm (exterior R) q J ≤
        ENNReal.ofReal B * annularSize G J q R (T q R r Λ M)

theorem uniform (q : ℕ) (R r Λ M p : ℝ) :
    ∃ B : ℝ, 0 < B ∧ (2 ≤ q → 0 < r → r < R → 1 ≤ Λ → 0 ≤ M → Uniform q R r Λ M p B) := by
  by_cases h : 2 ≤ q ∧ 0 < r ∧ r < R ∧ 1 ≤ Λ ∧ 0 ≤ M
  · obtain ⟨hq,hr,hR,hΛ,hm⟩ := h
    obtain ⟨C,hC,hc⟩ := tail hr hR hΛ hm p (by omega : 1 ≤ q) le_rfl
    obtain ⟨B,hB,hb⟩ := annular_bound q (hr.trans hR) (T_le q hr hR hΛ hm) hC
    refine ⟨B,hB,fun _ _ _ _ _ G J h => ?_⟩
    exact hb (fun _ hx => hR.trans_le hx) h.smooth h.second (hc G J h)
  · exact ⟨1,one_pos,fun hq hr hR hΛ hm => (h ⟨hq,hr,hR,hΛ,hm⟩).elim⟩

def B (q : ℕ) (R r Λ M p : ℝ) := (uniform q R r Λ M p).choose

theorem B_pos (q : ℕ) (R r Λ M p : ℝ) : 0 < B q R r Λ M p :=
  (uniform q R r Λ M p).choose_spec.1

theorem B_uniform (hq : 2 ≤ q) (hr : 0 < r) (hR : r < R) (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) :
    Uniform q R r Λ M p (B q R r Λ M p) :=
  (uniform q R r Λ M p).choose_spec.2 hq hr hR hΛ hm

end Curvature.Harmonic.ExteriorChart.Orders
