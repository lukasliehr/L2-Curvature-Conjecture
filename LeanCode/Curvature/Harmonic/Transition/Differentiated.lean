import Curvature.Harmonic.Transition.Differentiated.Cutoff
import Curvature.Harmonic.Transition.Three

/-!
# The two differentiated principal estimates

Step 3 of `st:fd019-2:atlas`. The finite sums in the two estimates
refer to *all* localized derivatives at the given order. Neither
estimate requires convergence of the next derivatives.
-/

open Filter MeasureTheory Metric Set Finset
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField Strong measure)
open RicciCoordinates (part)
open Absorption (cost cost_nonneg)

variable {ι : Type*} [Fintype ι] {u : ι → ℕ → Scalar} {U V : Set X} {c : X} {R : ℝ}
    {φ : Scalar} {f g w : ℕ → Scalar} {A : ℕ → MetricField} {B : MetricField}

open Differentiated

/-- At first order the coefficient derivative multiplies the derivative
of a localized first partial, up to a small cutoff term. -/
theorem differentiated_one (hR : 0 < R) (hc : Metric.closedBall c R ⊆ U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (hA : InverseConvergence U A B)
    (h : Small (ball c R) 2 w) (hf : Small (ball c R) 2 (fun n => principal (A n) (w n)))
    (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ∃ (C : ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (eLpNorm (principal (A n) (u₁ φ w i n)) 2 (measure c R)).toReal ≤
        b n + C * ∑ j, cost (ball c R) (u₁ φ w j n) := by
  have hi := ball_subset_closedBall.trans hc
  have hμ := Measure.restrict_mono_set (volume : Measure X) hi
  have hs (j n) := smooth_part hA.isOpen (hw n) j
  have ht (j) : Strong (measure c R) 3 (fun n => part j (w n)) 0 :=
    h.three hR (fun n => (hw n).mono hi) [j] (by simp)
  have he (a b) : Controlled (ball c R) (u₁ φ w) (fun n x =>
      φ x * (part i (fun y => A n y a b) x * part a (part b (w n)) x)) :=
    first_product hA.isOpen hc (hs b) hφ ((hA.first_entry i a b).mono_measure hμ)
      (ht b) b (fun _ => rfl) a
  have ht₀ : Strong (measure c R) 2 (fun n => part i (principal (A n) (w n))) 0 :=
    hf [i] (by simp)
  have hc₀ : Controlled (ball c R) (u₁ φ w)
      (fun n x => φ x * principal (A n) (part i (w n)) x) := by
    refine ((Controlled.small (cutoff_zero hφ ht₀)).sub
      (Controlled.sum fun a => Controlled.sum fun b => he a b)).congr isOpen_ball ?_
    intro n x hx
    rw [principal_part hA.isOpen (hw n) (hA.smooth n) (hi hx) i, mul_sub]
    simp only [Finset.mul_sum]
  exact (cutoff_principal hc (hs i) hA hφ (h [i] (by simp))
    (fun j => h [j,i] (by simp)) hc₀).bound

/-- At second order the terms with two derivatives on the coefficient
use the uniform norm of one localized second partial. The two remaining
terms are included separately even for repeated directions. -/
theorem differentiated_two (hR : 0 < R) (hc : Metric.closedBall c R ⊆ U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (hA : InverseConvergence U A B)
    (h : Small (ball c R) 3 w) (hf : Small (ball c R) 2 (fun n => principal (A n) (w n)))
    (hφ : ContDiff ℝ ∞ φ) (k : Fin 3 × Fin 3) :
    ∃ (C : ℝ) (b : ℕ → ℝ), Tendsto b atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (eLpNorm (principal (A n) (u₂ φ w k n)) 2 (measure c R)).toReal ≤
        b n + C * ∑ j, cost (ball c R) (u₂ φ w j n) := by
  obtain ⟨i,j⟩ := k
  have hi := ball_subset_closedBall.trans hc
  have hμ := Measure.restrict_mono_set (volume : Measure X) hi
  have hs (a b n) := smooth_part hA.isOpen (smooth_part hA.isOpen (hw n) b) a
  have ht (a b) : Strong (measure c R) 3 (fun n => part a (part b (w n))) 0 :=
    h.three hR (fun n => (hw n).mono hi) [a,b] (by simp)
  have he (a b l m) : Controlled (ball c R) (u₂ φ w) (fun n x =>
      φ x * (part l (fun y => A n y a b) x * part m (part a (part b (w n))) x)) :=
    first_product hA.isOpen hc (hs a b) hφ ((hA.first_entry l a b).mono_measure hμ)
      (ht a b) (a,b) (fun _ => rfl) m
  have he' (a b) : Controlled (ball c R) (u₂ φ w) (fun n x =>
      φ x * (part i (part j (fun y => A n y a b)) x * part a (part b (w n)) x)) :=
    second_product hc (hs a b) hφ ((hA.second_entry i j a b).mono_measure hμ)
      (a,b) (fun _ => rfl)
  have ht₀ : Strong (measure c R) 2 (fun n => part i (part j (principal (A n) (w n)))) 0 :=
    hf [i,j] (by simp)
  have hc₀ : Controlled (ball c R) (u₂ φ w)
      (fun n x => φ x * principal (A n) (part i (part j (w n))) x) := by
    refine ((Controlled.small (cutoff_zero hφ ht₀)).sub
      (Controlled.sum fun a => Controlled.sum fun b =>
        ((he' a b).add (he a b i j)).add (he a b j i))).congr isOpen_ball ?_
    intro n x hx
    rw [principal_part₂ hA.isOpen (hw n) (hA.smooth n) (hi hx) i j, mul_sub]
    simp only [Finset.mul_sum,mul_add]
  exact (cutoff_principal hc (hs i j) hA hφ (h [i,j] (by simp))
    (fun a => h [a,i,j] (by simp)) hc₀).bound

end Curvature.Harmonic.Transition
