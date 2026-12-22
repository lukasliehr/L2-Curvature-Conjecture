import Curvature.Exterior.LapseEquation.Product

/-!
# Time derivative of the maximal trace at a cap

For `st:fd094-1:lapse-size` the product chart's metric evolution
identifies each entry of the second form with the one-sided physical
jet. Consequently the trace vanishes on the original side. Uniqueness
of differentiation on the closed slab gives its full differential.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.LapseEquation

open Harmonic (X)
open Einstein (spacetime)
open Einstein.BottomConstraints (NormalExtension mem_domain)
open NormalFoliation (k mean time)
open RicciCoordinates (basis field)
open Sobolev (axis)

variable {p : Parameters} {η : ℝ} {f : Fields} (A : NormalExtension f.S univ f.n f.g)
    {z : Product}

theorem lapse_value (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) :
    lapse A z = f.lapse z.1 z.2 :=
  A.lapse_eq (x := spacetime z) ⟨mem_domain.mpr ⟨ht,mem_univ _⟩,hz⟩

theorem spatial_value (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) :
    spatial A z = field (f.spatial z.1) z.2 := by
  have he := A.spatial_eq (x := spacetime z) ⟨mem_domain.mpr ⟨ht,mem_univ _⟩,hz⟩
  rw [spatial,he]
  rfl

private theorem velocity (hz : z ∈ region A) (i j : Fin 3) :
    (fderiv ℝ A.G (spacetime z) (axis 0)).val i j =
      -2 * lapse A z * k (lapse A) (metric A) z (axis i) (axis j) := by
  let L := (Einstein.entry 3 i j).comp (selfAdjoint.submodule ℝ (Einstein.Mat 3)).subtypeL
  have he : (fun y => Chart.gram (spatial A y) (basis 3) i j) = L ∘ A.G ∘ spacetime := by
    funext y
    rw [spatial,RicciCoordinates.gram_form]
    rfl
  have hd := (A.spatial.contDiffAt (A.openSet.mem_nhds
    (show spacetime z ∈ A.V from hz))).differentiableAt (by simp)
  have hh := (block A).metric_evolution_entries hz (basis 3) i j
  have ht : spacetime.toContinuousLinearMap (time X) = axis 0 := Einstein.spacetime_time
  rw [he,(L.hasFDerivAt.comp z (hd.hasFDerivAt.comp z spacetime.hasFDerivAt)).fderiv] at hh
  change L (fderiv ℝ A.G (spacetime z) (spacetime.toContinuousLinearMap (time X))) = _ at hh
  rw [ht,RicciCoordinates.basis_apply,RicciCoordinates.basis_apply] at hh
  exact hh

variable (d : Input p η f)
include d

theorem second_entry (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) (i j : Fin 3) :
    k (lapse A) (metric A) z (axis i) (axis j) = f.k z.1 z.2 i j := by
  have hs : spacetime z ∈ f.D := mem_domain.mpr ⟨ht,mem_univ _⟩
  have hp := (block A).positive _ hz
  change _ = Einstein.BottomConstraints.second f.D f.n f.g (spacetime z) i j
  rw [Einstein.BottomConstraints.second,Matrix.smul_apply,smul_eq_mul,Fields.D,
    A.derivative d.geometry ⟨hs,hz⟩,velocity A hz,← A.lapse_eq ⟨hs,hz⟩]
  change _ = (-(2 * lapse A z)⁻¹) * _
  field_simp

theorem second_form (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) :
    k (lapse A) (metric A) z = field (f.k z.1) z.2 := by
  apply ContinuousLinearMap.coe_injective
  apply (basis 3).ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (basis 3).ext
  intro j
  simp only [RicciCoordinates.basis_apply]
  exact (second_entry A d hz ht i j).trans (RicciCoordinates.form_axis _ i j).symm

theorem trace_zero (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) :
    mean (spatial A) (k (lapse A) (metric A)) z = 0 := by
  rw [(block A).mean_coordinates hz (basis 3),spatial_value A hz ht,second_form A d hz ht]
  simp only [field,RicciCoordinates.gram_form,RicciCoordinates.basis_apply,
    RicciCoordinates.form_axis]
  exact d.maximal z.1 ht z.2

theorem trace_derivative (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) :
    fderiv ℝ (mean (spatial A) (k (lapse A) (metric A))) z = 0 := by
  let D := (Icc 0 f.S ×ˢ (univ : Set X)) ∩ region A
  have hu : UniqueDiffOn ℝ D :=
    ((uniqueDiffOn_Icc d.geometry.duration).prod uniqueDiffOn_univ).inter (block A).isOpen
  have hx : z ∈ D := ⟨⟨ht,mem_univ _⟩,hz⟩
  have hd := ((block A).mean_smooth.contDiffAt
    ((block A).isOpen.mem_nhds hz)).differentiableAt (by simp)
  exact Chart.hasFDerivAt_unique_on (hu z hx) hx hd.hasFDerivAt (hasFDerivAt_const (0:ℝ) z)
    (fun _ hy => trace_zero A d hy.2 hy.1.1)

end Curvature.Exterior.LapseEquation
