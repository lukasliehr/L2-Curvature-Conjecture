import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Recovering a multilinear derivative from finite-dimensional variations

Only equality as germs at parameter zero is used. The base point and
both tuples of directions may be in infinite-dimensional normed spaces.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

def variation {D : Type*} [AddCommMonoid D] [Module ℝ D] (z : D) (u : Fin m → D) (t : Fin m → ℝ) : D :=
  z + ∑ i, t i • u i

@[simp] theorem variation_zero (z : E) (u : Fin m → E) : variation z u 0 = z := by
  simp [variation]

theorem variation_continuous (z : E) (u : Fin m → E) : Continuous (variation z u) :=
  continuous_const.add (continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).smul continuous_const))

private def linearPart (u : Fin m → E) : (Fin m → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (u i)

private theorem linearPart_apply (u : Fin m → E) (t : Fin m → ℝ) :
    linearPart u t = ∑ i, t i • u i := by
  simp only [linearPart,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

private theorem linearPart_single (u : Fin m → E) (i : Fin m) :
    linearPart u (Pi.single i (1 : ℝ)) = u i := by
  simp [linearPart_apply, Pi.single_apply, ite_smul]

theorem variation_derivative {z : E} {f : E → F} (hf : ContDiffAt ℝ ∞ f z)
    (u : Fin m → E) :
    iteratedFDeriv ℝ m (f ∘ variation z u) 0 (fun i => Pi.single i (1:ℝ)) =
      iteratedFDeriv ℝ m f z u := by
  let g := fun x => f (z+x)
  have hg : ContDiffAt ℝ ∞ g 0 := by
    have hh : ContDiffAt ℝ ∞ f (z + 0) := by simpa
    exact hh.comp _ (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U,hU,hg'⟩ := hg.contDiffOn
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m) (by simp)
  obtain ⟨S,hS,ho,hz⟩ := mem_nhds_iff.mp hU
  have ht := ho.preimage (linearPart u).continuous
  have hz' : linearPart u 0 ∈ S := by simpa
  have hh := (linearPart u).iteratedFDerivWithin_comp_right (hg'.mono hS)
    ho.uniqueDiffOn ht.uniqueDiffOn hz' (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ ht hz', iteratedFDerivWithin_of_isOpen _ ho hz'] at hh
  have he : f ∘ variation z u = g ∘ linearPart u := by
    funext t
    simp [variation,g,linearPart_apply]
  rw [he,hh,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [map_zero, linearPart_single, g, iteratedFDeriv_comp_add_left, add_zero]

theorem variation_local {z : E} {f : E → F} (hf : ContDiffAt ℝ ∞ f z)
    {u v : Fin m → E} (h : f ∘ variation z u =ᶠ[𝓝 0] f ∘ variation z v) :
    iteratedFDeriv ℝ m f z u = iteratedFDeriv ℝ m f z v := by
  rw [← variation_derivative hf u, ← variation_derivative hf v,
    (h.iteratedFDeriv ℝ m).eq_of_nhds]

end

end Curvature.Extension.Classical.Interior
