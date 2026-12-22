import Curvature.Sharp.MixedL4.Reconstruction
import Curvature.Sharp.MixedL4.Commute

/-!
# Spatial supremum from first derivative blocks

Lemma `sc:sharp:mixed-L4` (c). The sums of the individual derivatives
are controlled in `partials` and `real_partials`. With a weak gradient
one may instead sum the whole projected derivative tuple, omitting
index zero. The same constant works for fixed and constant time inputs.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.MixedL4

open Sobolev (L2Class Gradient HasWeakGradient Hs axis)

variable {T : ℝ} (C : Cutoff)

theorem gradient {f : L2Class 2 ℂ} {g : L2Class 2 (Gradient 2 ℂ)}
    (h : HasWeakGradient ⊤ f g) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) *
      (‖f‖ₑ + ∑' j : ℕ, ‖project C (j+1) g‖ₑ) := by
  refine split_sum (project_hasSum C f) (a := fun j => ‖project C j g‖ₑ) (low C f)
    (fun j hj => ?_)
  rw [← commute C j h]
  exact band_sup (project_localized C j f) hj

theorem real_gradient {f : L2Class 2 ℝ} {g : L2Class 2 (Gradient 2 ℝ)}
    (h : HasWeakGradient ⊤ f g) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) *
      (‖f‖ₑ + ∑' j : ℕ, ‖realProject C (j+1) g‖ₑ) := by
  refine split_sum (realProject_hasSum C f) (a := fun j => ‖realProject C j g‖ₑ)
    (real_low C f) (fun j hj => ?_)
  rw [← real_commute C j h]
  exact real_band_sup (realProject_localized C j f) hj

theorem order_one (v : H 1 ℂ) :
    let f := Hs.physical zero_le_one v
    ∃ g : L2Class 2 (Gradient 2 ℂ), HasWeakGradient ⊤ f g ∧
      eLpNorm f ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) *
        (‖f‖ₑ + ∑' j : ℕ, ‖project C (j+1) g‖ₑ) := by
  obtain ⟨g,hg⟩ := v.exists_gradient
  exact ⟨g,hg,gradient C hg⟩

theorem real_order_one (v : Hs.realSpace 1 2 ℝ) :
    let f := Hs.realPhysical zero_le_one v
    ∃ g : L2Class 2 (Gradient 2 ℝ), HasWeakGradient ⊤ f g ∧
      eLpNorm f ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) *
        (‖f‖ₑ + ∑' j : ℕ, ‖realProject C (j+1) g‖ₑ) := by
  obtain ⟨g,hg⟩ := Hs.real_exists_gradient v
  exact ⟨g,hg,real_gradient C hg⟩

theorem fixed (hT : 0 < T) (v : L2Class 2 ℂ) :
    eLpNorm (fun z : ℝ × X => v z.2) ⊤ (slab T) ≤
      ENNReal.ofReal (kernelConstant 1) * (‖v‖ₑ +
        ∑ i, ∑' j, eLpNorm (fun x => fderiv ℝ (rep (project C j v)) x (axis i)) 2 volume) :=
  (constant_sup hT v).trans_le (partials C v)

theorem real_fixed (hT : 0 < T) (v : L2Class 2 ℝ) :
    eLpNorm (fun z : ℝ × X => v z.2) ⊤ (slab T) ≤
      ENNReal.ofReal (kernelConstant 1) * (‖v‖ₑ + ∑ i, ∑' j,
        eLpNorm (fun x => fderiv ℝ (realRep (realProject C j v)) x (axis i)) 2 volume) :=
  (constant_sup hT v).trans_le (real_partials C v)

end Curvature.Sharp.MixedL4
