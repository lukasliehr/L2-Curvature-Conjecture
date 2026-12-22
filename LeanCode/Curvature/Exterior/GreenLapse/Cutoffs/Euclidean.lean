import Curvature.Exterior.GreenLapse.Abstract.Basic
import Curvature.Analysis.RadialCutoff
import Curvature.Extension.Ball.Density.Pointwise
import Curvature.Sobolev.ThreeSmooth

/-!
# Radial tests for a local Poisson estimate

For `st:fd094-1:green-lapse` the second test equals one across
the entire closed transition annulus of the first test. Both vanish
outside the large ball, with the opposite plateau values near its
centre.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X)
open Hilbert.ManifoldEnergy (tests)
open RadialCutoff (η c₀)
open Extension.Ball.Density (D₁ D₁_smul_bound)
open Extension.Ball.Density.Radial (radius)
open Sobolev (classicalGradient)

private theorem product_bound {v w : X → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    {x : X} (hv' : v x ∈ Icc (0:ℝ) 1) (hw' : w x ∈ Icc (0:ℝ) 1) :
    ‖D₁ (v • (fun x => 1 - w x)) x‖ ≤ ‖D₁ w x‖ + ‖D₁ v x‖ := by
  have h : ContDiff ℝ ∞ (fun x => 1 - w x) := contDiff_const.sub hw
  have he : D₁ (fun x => 1 - w x) x = -D₁ w x := by
    rw [D₁,fderiv_const_sub]
    rfl
  have hl := D₁_smul_bound hv.contDiffAt (h.contDiffAt (x := x))
  rw [he,norm_neg,Real.norm_of_nonneg hv'.1,Real.norm_of_nonneg (sub_nonneg.mpr hw'.2)] at hl
  exact hl.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hv'.2)
    (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ hw'.1)))

theorem euclidean_cutoffs (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ χ θ : tests X,
      tsupport χ.val ⊆ ball x r ∧ tsupport θ.val ⊆ ball x r ∧
      (∀ y, χ.val y ∈ Icc (0:ℝ) 1) ∧
      (∀ y, ‖classicalGradient χ.val y‖ ≤ 12 * c₀ / r) ∧
      (∀ y, ‖classicalGradient θ.val y‖ ≤ 12 * c₀ / r) ∧
      (∀ y, classicalGradient χ.val y ≠ 0 → θ.val y = 1) ∧
      EqOn χ.val (fun _ => 1) (ball x (r/4)) ∧ EqOn θ.val (fun _ => 0) (ball x (r/4)) := by
  have h₁ : r/4 < r/2 := by linarith
  have h₂ : r/2 < 3*r/4 := by linarith
  have h₃ : 3*r/4 < 7*r/8 := by linarith
  obtain ⟨hl,_,_,hl',hl₁,hlD⟩ := radial_cutoff (Or.inr rfl) x (by positivity) h₁
  obtain ⟨hm,hk,hs,hm',hm₁,hmD⟩ := radial_cutoff (Or.inr rfl) x (by positivity) h₂
  obtain ⟨hu,hk',hs',hu',_,huD⟩ := radial_cutoff (Or.inr rfl) x (by positivity) h₃
  let θ := η x (3*r/4) (7*r/8) • (fun y => 1 - η x (r/4) (r/2) y)
  have hθ : ContDiff ℝ ∞ θ := hu.smul (contDiff_const.sub hl)
  refine ⟨⟨_,hm.contMDiff,hk⟩,⟨θ,hθ.contMDiff,hk'.smul_right⟩,
    hs.trans (ball_subset_ball (by linarith)),?_,hm',?_,?_,?_,
    hm₁.mono (ball_subset_ball h₁.le),?_⟩
  · exact (tsupport_smul_subset_left _ _).trans (hs'.trans (ball_subset_ball (by linarith)))
  · intro y
    refine (hmD y).1.trans ?_
    rw [show 3*r/4 - r/2 = r/4 by ring,inv_div]
    have := RadialCutoff.c₀_ge
    field_simp
    linarith
  · intro y
    refine (product_bound hu hl (hu' y) (hl' y)).trans ?_
    refine (add_le_add (hlD y).1 (huD y).1).trans_eq ?_
    rw [show r/2 - r/4 = r/4 by ring,show 7*r/8 - 3*r/4 = r/8 by ring,inv_div,inv_div]
    ring
  · intro y hy
    have ha : radius x y ∈ Icc (r/2 + (3*r/4 - r/2)/4) (r/2 + 3*(3*r/4 - r/2)/4) :=
      by_contra fun h => hy (RadialCutoff.outside_jets h₂ h).1
    have ho := RadialCutoff.inner_one h₃ (x := y) (c := x) (by linarith [ha.2])
    have hi := RadialCutoff.outer_zero h₁ (x := y) (c := x) (by linarith [ha.1])
    change θ y = 1
    simp [θ,ho,hi]
  · intro y hy
    change θ y = 0
    simp [θ,hl₁ hy]

end Curvature.Exterior.GreenLapse
