import Curvature.Initial.Annulus.Auxiliary.Scale
import Curvature.Initial.Annulus.Auxiliary.Inverse

/-!
# The annulus constants for the normalized auxiliary fields

Lemma 46.3(5), `st:initial-defects:aux`. The bound at order m uses
only that order of the annulus witness, the cutoff and m. All
dependence on the size of the datum remains linear.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Extension.Classical (Choices Setup Matrix3)
open Weighted (JetIndex)
set_option synthInstance.maxSize 1024

def metricCost (χ : Cutoff) (m : ℕ) (M : ℝ) :=
  2^m * ‖scale‖ * (4^m * χ.size m) * (4^m * M)

def secondCost (χ : Cutoff) (m : ℕ) (M : ℝ) :=
  projectCost m (‖(1 : Matrix3)‖ + metricCost χ m M) *
    (2^m * ‖scale‖ * (4^m * χ.size m) * (4^(m+1) * M))

def L (χ : Cutoff) (m : ℕ) (M : ℝ) :=
  max 1 ((Fintype.card (JetIndex m):ℝ) * (metricCost χ m M + secondCost χ m M))

theorem L_ge (χ : Cutoff) (m : ℕ) (M : ℝ) : 1 ≤ L χ m M := le_max_left _ _

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

theorem metric_bound (m : ℕ) :
    Bound m (fun x => D.g x - 1) (metricCost p.cut m (p.W.Cm m) * D.d.η.toReal) := by
  have hh := Bound.bilinear scale (cut_bound p m) (fields_bound D m).1
  have he : (fun x => D.g x - 1) =
      fun x => scale (CutoffInput.ξ p x) (D.h x - 1) := by
    funext x
    rw [CutoffInput.g,add_sub_cancel_left]
    rfl
  rw [he]
  refine hh.mono le_rfl (le_of_eq ?_)
  unfold metricCost
  ring

theorem second_bound (m : ℕ) :
    Bound m D.k (secondCost p.cut m (p.W.Cm m) * D.d.η.toReal) := by
  have hg : Bound m D.g (‖(1:Matrix3)‖ + metricCost p.cut m (p.W.Cm m)) := by
    have hu := (Bound.const m (1:Matrix3)).add (metric_bound D m)
    simp only [add_sub_cancel] at hu
    have hn : 0 ≤ metricCost p.cut m (p.W.Cm m) := by
      have hh := (p.W.annular_pos m).le
      have hc : 0 ≤ p.cut.size m := ENNReal.toReal_nonneg
      unfold metricCost
      positivity
    exact hu.mono le_rfl (add_le_add le_rfl (mul_le_of_le_one_right hn (size_one D)))
  have hw := Bound.bilinear scale (cut_bound p m) (fields_bound D m).2
  refine (hg.projected (elliptic D) hw).mono le_rfl (le_of_eq ?_)
  unfold secondCost
  ring

theorem annular (m : ℕ) :
    annularNorm D.g D.k m ≤ ENNReal.ofReal (L p.cut m (p.W.Cm m) * D.d.η.toReal) := by
  have h := metric_bound D m
  have k := second_bound D m
  refine (add_le_add h.cNorm_le k.cNorm_le).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) h.nonneg) (mul_nonneg (by positivity) k.nonneg)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_add,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg

end Curvature.Initial.Annulus.Auxiliary
