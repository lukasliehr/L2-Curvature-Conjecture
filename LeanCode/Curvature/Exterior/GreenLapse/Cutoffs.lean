import Curvature.Exterior.GreenLapse.Cutoffs.Euclidean
import Curvature.Exterior.GreenLapse.Metric

/-!
# Transfer of the two test cutoffs to the metric

For `st:fd094-1:green-lapse` the covector comparison costs one factor
of √Λ. It also shows that the transition of χ for the metric lies in
the region where θ is one.
-/

open Metric Set
open scoped Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X)
open Hilbert.ManifoldEnergy (tests)
open RadialCutoff (c₀)
open Sobolev (classicalGradient)

def cutoffCost (Λ : ℝ) := 12 * c₀ * √Λ

variable {Λ r : ℝ}

theorem cutoffCost_pos (hΛ : 1 ≤ Λ) : 0 < cutoffCost Λ := by
  have := RadialCutoff.c₀_ge
  unfold cutoffCost
  positivity

theorem Metric.cutoffs {g : Parabolic.Graph.Field} (h : Metric Λ g) (x : X) (hr : 0 < r) :
    ∃ χ θ : tests X, Cutoffs h.riemannian (ball x r) r (cutoffCost Λ) χ θ ∧
      EqOn χ.val (fun _ => 1) (ball x (r/4)) ∧ EqOn θ.val (fun _ => 0) (ball x (r/4)) := by
  obtain ⟨χ,θ,hs,hs',hb,hχ,hθ,ht,h₁,h₀⟩ := euclidean_cutoffs x hr
  have H (u : X → ℝ) (y : X) (hu : ‖classicalGradient u y‖ ≤ 12 * c₀ / r) :
      h.riemannian.differentialNorm u y ≤ cutoffCost Λ / r := by
    refine (h.differential_le u y).trans
      ((mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg Λ)).trans_eq ?_)
    rw [← mul_div_assoc,mul_comm,cutoffCost]
  refine ⟨χ,θ,⟨hs,hs',hb,fun y => H _ y (hχ y),fun y => H _ y (hθ y),?_⟩,h₁,h₀⟩
  intro y hy
  refine ht y (fun he => hy ?_)
  exact le_antisymm ((h.differential_le χ.val y).trans_eq (by rw [he,norm_zero,mul_zero]))
    (h.riemannian.differentialNorm_nonneg _ _)

end Curvature.Exterior.GreenLapse
