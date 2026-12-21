import Curvature.Restart.ChangeVariables.Norms
import Curvature.Measure.Mollifier

/-!
# Lebesgue pullback by a Euclidean diffeomorphism

Lemma `st:fm198-1:change-variables`. The inverse derivative
controls pullback in L², the forward derivative controls the
reverse comparison, and the L∞ size is preserved. These statements
also hold on the completed Lebesgue spaces, including empty charts.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Restart.ChangeVariables
variable {F : OpenPartialHomeomorph X X} {L : ℝ}
    (hF : ContDiffOn ℝ ∞ F F.source) (hG : ContDiffOn ℝ ∞ F.symm F.target)

variable {V : Type*} [NormedAddCommGroup V] [SecondCountableTopology V] {f : X → V}

include hF hG

theorem pullback (hL : 0 < L)
    (hb : eLpNorm (fderiv ℝ F.symm) ⊤ (volume.restrict F.target) ≤ ENNReal.ofReal L)
    (hf : MemLp f 2 (volume.restrict F.target)) :
    MemLp (f ∘ F) 2 (volume.restrict F.source) ∧
    eLpNorm (f ∘ F) 2 (volume.restrict F.source) ≤
      ENNReal.ofReal (L ^ (3/2:ℝ)) * eLpNorm f 2 (volume.restrict F.target) ∧
    eLpNorm (f ∘ F) ⊤ (volume.restrict F.source) = eLpNorm f ⊤ (volume.restrict F.target) ∧
    (eLpNorm (fderiv ℝ F) ⊤ (volume.restrict F.source) ≤ ENNReal.ofReal L →
      eLpNorm f 2 (volume.restrict F.target) ≤
        ENNReal.ofReal (L ^ (3/2:ℝ)) * eLpNorm (f ∘ F) 2 (volume.restrict F.source)) :=
  ⟨mem_two hF hG hL hb hf,pullback_two hF hG hL hb f,pullback_top hF hG f,
    fun h => reverse_two hF hG hL h f⟩

theorem completed_top
    (hf : AEStronglyMeasurable (α := NullMeasurableSpace X (volume.restrict F.target))
      f (volume.restrict F.target).completion) :
    eLpNorm (α := NullMeasurableSpace X (volume.restrict F.source))
      (f ∘ F) ⊤ (volume.restrict F.source).completion =
    eLpNorm (α := NullMeasurableSpace X (volume.restrict F.target))
      f ⊤ (volume.restrict F.target).completion := by
  have hm := aestronglyMeasurable_of_completion (μ := volume.restrict F.target) hf
  exact (eLpNorm_completion_eq (μ := volume.restrict F.source) (measurable (F := F) hG hm) ⊤).trans
    ((pullback_top hF hG f).trans (eLpNorm_completion_eq hm ⊤).symm)

theorem completed_two (hL : 0 < L)
    (hb : eLpNorm (fderiv ℝ F.symm) ⊤ (volume.restrict F.target) ≤ ENNReal.ofReal L)
    (hf : MemLp (α := NullMeasurableSpace X (volume.restrict F.target))
      f 2 (volume.restrict F.target).completion) :
    MemLp (α := NullMeasurableSpace X (volume.restrict F.source))
      (f ∘ F) 2 (volume.restrict F.source).completion ∧
    eLpNorm (α := NullMeasurableSpace X (volume.restrict F.source))
      (f ∘ F) 2 (volume.restrict F.source).completion ≤
      ENNReal.ofReal (L ^ (3/2:ℝ)) *
        eLpNorm (α := NullMeasurableSpace X (volume.restrict F.target))
          f 2 (volume.restrict F.target).completion := by
  have hm := (memLp_completion_iff (μ := volume.restrict F.target)).mp hf
  have hh := mem_two hF hG hL hb hm
  refine ⟨(memLp_completion_iff (μ := volume.restrict F.source) (f := f ∘ F) (p := 2)).mpr hh,?_⟩
  exact (eLpNorm_completion_eq hh.1 2).trans_le ((pullback_two hF hG hL hb f).trans_eq
    (congrArg (ENNReal.ofReal (L ^ (3/2:ℝ)) * ·) (eLpNorm_completion_eq hm.1 2).symm))

end Curvature.Restart.ChangeVariables
