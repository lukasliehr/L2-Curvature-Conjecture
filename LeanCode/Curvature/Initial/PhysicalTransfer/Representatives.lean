import Curvature.Initial.PhysicalTransfer.Physical

/-!
# Completed and weak sizes for the normalized input

For `st:physical-metric:word-transfer:normalized`, the weighted
terms of the selected physical metric are measured with the same
classical partials before and after completion. The input norms are
on the original unit ball. The normalized cutoff keeps its scaled
argument even on both transition spheres.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.PhysicalTransfer
open Extension.Classical (X Sym eSym Matrix3 matrixField Choices Setup)
open Parabolic.Graph (Field)
open Sobolev (classicalGradient Gradient gradient_norm_sq axis S₃)
open Inversion (G defect n₀ n₁ N δ)
open Annulus (CutoffInput Parameters)
open Weighted (unweightedNorm weightedNorm)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Extension.Classical (classicalPartial B sumNorm)
open Weighted (JetIndex degree vol)
open Annulus.Defects (sup_completed)
open Annulus.Preparation (sup)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

def weightedTerm (α : JetIndex 2) (z : X) :=
  (1 + ‖z‖) ^ (-(-1/2:ℝ) - 3/2 + (degree α.val : ℝ)) • classicalPartial α.val (physical D) z

theorem weighted_completion :
    (∑ α : JetIndex 2, eLpNorm (α := NullMeasurableSpace X volume)
      (weightedTerm D α) 2 (volume : Measure X).completion) =
      sumNorm ⊤ 2 (-1/2) (physical D) := by
  have hh : ContDiff ℝ ∞ (physical D) := D.physical.smooth.1.sub contDiff_const
  rw [← Atoms.weightedSum_eq hh]
  refine Finset.sum_congr rfl fun α _ => eLpNorm_completion_eq ?_ 2
  have hc : Continuous (classicalPartial α.val (physical D)) :=
    (Parabolic.Graph.Coefficient.directional_smooth hh _).continuous
  have hw : Continuous (weightedTerm D α) := by
    unfold weightedTerm
    exact ((continuous_const.add continuous_norm).rpow_const
      (fun z => Or.inl (show (1:ℝ) + ‖z‖ ≠ 0 by positivity))).smul hc
  exact hw.aestronglyMeasurable

theorem representatives :
    D.d.η = Cap.integer (vol (B 1)) 2 (fun x => D.d.g x - eSym) +
      Cap.integer (vol (B 1)) 1 D.d.k ∧
    (∀ x, D.h x = D.g₀ ((4:ℝ) • x) ∧ D.g x = 1 + p.cut.χ ((4:ℝ) • x) • (D.h x - 1)) ∧
    Cap.integer volume 2 (defect D.g) = unweightedNorm ⊤ 2 (defect D.g) ∧
    eLpNorm (α := NullMeasurableSpace X volume) (defect D.h) ⊤
        (volume : Measure X).completion = sup D.h ∧
    eLpNorm (α := NullMeasurableSpace X volume) (defect D.g) ⊤
        (volume : Measure X).completion = sup D.g :=
  ⟨Cap.input_size D,fun x => ⟨(Cap.fields D x).1,(Cap.fields D x).2.2.1⟩,
    Cap.integer_global (Inversion.defect_smooth D.smooth_metric) 2,
    sup_completed D.physical_smooth.1,sup_completed D.smooth_metric⟩

end Curvature.Initial.PhysicalTransfer
