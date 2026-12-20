import Curvature.Elliptic.GradientEstimates.Equation

/-!
# Energy representative for positive-order derivatives

For `st:elliptic:potential-window:gradient` pick any positive coordinate
of the multi-index. Apply the last derivative to u first and the other
derivatives to this component of the gradient. Weak uniqueness handles
all choices of distinguished coordinate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Distributions
noncomputable section

namespace Curvature.Elliptic.GradientEstimates
open Sobolev Mixed QuotientEnergy

variable {u : Field ℝ} {G U V : Field Point} {η : MultiIndex 3} {k : Index}

theorem energy_representative (hu : WeakGradient ⊤ u G)
    (hη : HasWeakPartial ⊤ η G U) (hα : HasWeakPartial ⊤ (η + unitIndex k) G V)
    (hm : MemLp U 2 volume) (hv : MemLp V 2 volume) :
    ∃ w : DotH1 ℝ ℝ, HasWeakPartial ⊤ (η + unitIndex k) u w.value ∧
      V =ᵐ[volume] w.gradient := by
  let f := fun x => U x k
  have he : HasWeakPartial ⊤ (η + unitIndex k) u f := by
    refine ((hu.2 k).append (hη.postcomp (EuclideanSpace.proj k : Point →L[ℝ] ℝ))).perm ?_
    exact List.perm_append_comm.trans (Weighted.coordinateDirections_step η k).symm
  have hg (i : Index) : Partial ⊤ i f (fun x => V x i) := by
    refine HasWeakDeriv.of_append he ?_
    refine ((hu.2 i).append (hα.postcomp (EuclideanSpace.proj i : Point →L[ℝ] ℝ))).perm ?_
    exact List.perm_append_comm
  obtain ⟨w,hw,hg'⟩ := (Homogeneous.h1_l6 ℝ (G := V) (hm.eval_piLp k)
    hg (fun i => hv.eval_piLp i)).2.2
  exact ⟨w,HasWeakDeriv.congr he EventuallyEq.rfl (ae_restrict_of_ae hw.symm),hg'.symm⟩

end Curvature.Elliptic.GradientEstimates
