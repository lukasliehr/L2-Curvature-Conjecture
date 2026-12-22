import Curvature.Exterior.GreenLapse.Identify.Completion
import Curvature.Exterior.GreenLapse.Sobolev
import Curvature.Einstein.EndWaves.Transfer.WeightedValue

/-!
# Identifying a finite-energy Poisson solution on the global chart

In `st:fd094-1:green-lapse` transfer both norms to Euclidean space.
One sequence of compact smooth approximants works for the value and
the gradient together. Comparing the errors back to the metric norms
gives membership of the energy graph before using the equation.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GreenLapse.Metric

open Harmonic (X volumeMeasure laplacian)
open Hilbert Hilbert.ManifoldEnergy
open Parabolic.Graph (Field)
open Sobolev (classicalGradient)

variable {Λ S : ℝ} {g : Field} (h : Metric Λ g) {w : X → ℝ}

theorem graph (hw : ContDiff ℝ ∞ w) (h6 : MemLp w 6 (volumeMeasure h.riemannian))
    (h2 : MemLp (h.riemannian.differentialNorm w) 2 (volumeMeasure h.riemannian)) :
    EnergyGraph (volumeMeasure h.riemannian) (tests X)
      (differential h.riemannian (frame h.riemannian)) w
      (d h.riemannian (frame h.riemannian) w) := by
  have hw' : ContDiff ℝ 1 w := hw.of_le (by simp)
  have he6 : MemLp w 6 volume :=
    ⟨hw.continuous.aestronglyMeasurable,
      (h.six_comparison w).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h6.2)⟩
  have he2 : MemLp (classicalGradient w) 2 volume :=
    ⟨(Sobolev.classicalGradient_continuous hw').aestronglyMeasurable,
      (h.two_comparison w).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2.2)⟩
  obtain ⟨v,hk,hv,ht⟩ := Sobolev.sobolev_three_approximation
    (Einstein.EndWaves.Transfer.classical_weak hw') he2 (.inl he6)
  refine Identify.graph hw.contMDiff h6 h2 v (fun n => (hv n).contMDiff) hk ?_
  let a := ENNReal.ofReal (Λ ^ (1/4:ℝ))
  let b := ENNReal.ofReal (Λ ^ (5/4:ℝ))
  have hl := ENNReal.Tendsto.const_mul (a := a + b) ht
    (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) ?_
  intro n
  dsimp only
  rw [mul_add, ← Sobolev.classicalGradient_sub (hv n) hw]
  exact add_le_add
    ((h.six_comparison (v n - w)).1.trans (mul_le_mul_left (le_self_add : a ≤ a+b) _))
    ((h.two_comparison (v n - w)).1.trans (mul_le_mul_left (le_add_self : b ≤ a+b) _))

/-- The classical representative of the Green inverse. Neither
positivity nor an extra decay hypothesis is needed for uniqueness. -/
theorem identify (hS : SobolevBound h.riemannian S) (hw : ContDiff ℝ ∞ w)
    (h6 : MemLp w 6 (volumeMeasure h.riemannian))
    (h2 : MemLp (h.riemannian.differentialNorm w) 2 (volumeMeasure h.riemannian))
    (F : Green.Source h.riemannian)
    (hF : ⇑F =ᵐ[volumeMeasure h.riemannian] fun x => -laplacian h.riemannian w x) :
    ⇑(Green.inverse hS F).value =ᵐ[volumeMeasure h.riemannian] w :=
  (Identify.unique hS hw.contMDiff (h.graph hw h6 h2) F hF).1

end Curvature.Exterior.GreenLapse.Metric
