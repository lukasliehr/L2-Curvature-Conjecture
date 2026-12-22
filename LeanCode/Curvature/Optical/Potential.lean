import Curvature.Optical.Potential.Pointwise

/-!
# Separating the time derivative of the curvature potential

Lemma 72.14 (`st:fd096-1:acceleration-potential`). The two tensors
are specified by all their real entries in the given parallel pair.
The weak derivative is taken with respect to the product Lebesgue
measure on the open slab. The resulting equality applies to arbitrary
spacetime tests, without a boundary term.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Potential.Frame

open Sharp (X slab)
open Bel.Null (Index)
open Sobolev (HasWeakDeriv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} {H : BroadFace.Chart s Λ E M}
    (f : Frame H) {w dw r : Base → X}

theorem integrable_G (hr : MemLp r 2 (slab s)) (i j : Index) :
    LocallyIntegrableOn (f.G r i j) (region s) volume := by
  rw [Sharp.slab_open] at hr
  have he : LocallyIntegrableOn r (region s) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hr.locallyIntegrable (by norm_num))
  have hl := ((f.lower_continuous i j).mono (t := (region s : Set Base)) fun _ hz => inside hz
    ).locallyIntegrableOn (μ := volume) (region s).isOpen.measurableSet
  exact hl.sub (((component i j).locallyIntegrableOn_comp he).smul (1/2 : ℝ))

theorem weak (h : Data s w dw r (curvature H)) (i j : Index) :
    HasWeakDeriv volume (region s) [time] (f.P w i j) (f.spatial i j - f.G r i j) :=
  separate h i j (f.K_one i j) (f.B_one i j)
    (fun _ hz => f.spatial_equation hz i j)

theorem integrable_spatial (h : Data s w dw r (curvature H)) (i j : Index) :
    LocallyIntegrableOn (f.spatial i j) (region s) volume := by
  have he := (f.weak h i j).target.add (f.integrable_G h.error i j)
  rwa [sub_add_cancel] at he

theorem measurable (h : Data s w dw r (curvature H)) (i j : Index) :
    AEStronglyMeasurable (f.P w i j) (slab s) ∧ AEStronglyMeasurable (f.G r i j) (slab s) := by
  rw [Sharp.slab_open]
  exact ⟨(f.weak h i j).source.aestronglyMeasurable,(f.integrable_G h.error i j).aestronglyMeasurable⟩

theorem acceleration_potential (h : Data s w dw r (curvature H)) (i j : Index) :
    LocallyIntegrableOn (f.P w i j) (region s) volume ∧
    LocallyIntegrableOn (f.G r i j) (region s) volume ∧
    ∀ φ : 𝓓(region s,ℝ), (∫ z, φ z * f.spatial i j z) =
      -(∫ z, fderiv ℝ φ z time * f.P w i j z) + ∫ z, φ z * f.G r i j z :=
  distribution (i := i) (j := j) (k := f.K i j) (χ := f.B i j) (W := w)
    (R := f.lower i j) (E := r) (f.weak h i j) (f.integrable_spatial h i j)

end Curvature.Optical.Potential.Frame
