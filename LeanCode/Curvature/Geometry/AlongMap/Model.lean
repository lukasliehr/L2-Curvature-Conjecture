import Curvature.Geometry.AlongMap.Mixed
import Curvature.Geometry.ChartChange
import Curvature.Geometry.Curvature

/-!
# Covariant differentiation in target coordinates

The chain rule acts on a single parameter line even in the iterated
identity. Both mixed derivatives of the map cancel, leaving the full
curvature operator of the target chart.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.AlongMap

open Chart

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H V W : P → E} {s t a x : P} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    {Γ : E → E →L[ℝ] E →L[ℝ] E}

def coordinateD (Γ : E → E →L[ℝ] E →L[ℝ] E) (H : P → E) (a : P) (V : P → E) (x : P) :=
  part a V x + Γ (H x) (part a H x) (V x)

theorem coordinates_continuous (hΓ : ContinuousAt Γ (H x))
    (hH : RegularAt a H x) (hV : RegularAt a V x) :
    ContinuousAt (coordinateD Γ H a V) x :=
  hV.derivative.add (((hΓ.comp hH.continuous).clm_apply hH.derivative).clm_apply hV.continuous)

theorem coordinates_regular (hΓ : ContDiffAt ℝ 1 Γ (H x)) (hH : MixedAt s t H x)
    (hV : MixedAt s t V x) : RegularAt t (coordinateD Γ H s V) x :=
  hV.right_left.add (((hH.right.comp hΓ).apply hH.right_left).apply hV.right)

theorem coordinates_second (hΓ : DifferentiableAt ℝ Γ (H x)) (hH : MixedAt s t H x)
    (hV : MixedAt s t V x) :
    coordinateD Γ H t (coordinateD Γ H s V) x =
      part t (part s V) x + (fderiv ℝ Γ (H x) (part t H x) (part s H x) (V x) +
        Γ (H x) (part t (part s H) x) (V x) + Γ (H x) (part s H x) (part t V x)) +
        (Γ (H x) (part t H x) (part s V x) +
          Γ (H x) (part t H x) (Γ (H x) (part s H x) (V x))) := by
  have h := line_add hV.right_left.has (line_apply
    (line_apply (line_comp hH.right.has hΓ) hH.right_left.has) hV.right.has)
  change lineDeriv ℝ (fun y => part s V y + (Γ ∘ H) y (part s H y) (V y)) x t +
    Γ (H x) (part t H x) (part s V x + Γ (H x) (part s H x) (V x)) = _
  rw [h.lineDeriv, _root_.add_apply, map_add]
  rfl

variable [FiniteDimensional ℝ E]

theorem coordinates_curvature (hΓ : DifferentiableAt ℝ Γ (H x)) (hH : MixedAt s t H x)
    (hV : MixedAt s t V x) :
    coordinateD Γ H t (coordinateD Γ H s V) x -
      coordinateD Γ H s (coordinateD Γ H t V) x =
        curvatureOp Γ (H x) (part t H x) (part s H x) (V x) := by
  rw [coordinates_second hΓ hH hV, coordinates_second hΓ hH.symm hV.symm,
    hH.commute,hV.commute,curvatureOp_apply]
  abel

theorem coordinates_torsion (hg : IsMetricOn g U) (hx : H x ∈ U) (hH : MixedAt s t H x) :
    coordinateD (christoffel g) H s (part t H) x =
      coordinateD (christoffel g) H t (part s H) x := by
  rw [coordinateD,coordinateD,hH.commute,hg.christoffel_symm hx]

omit [FiniteDimensional ℝ E] in
theorem coordinates_compatible (hg : IsMetricOn g U) (hx : H x ∈ U)
    (hH : RegularAt a H x) (hV : RegularAt a V x) (hW : RegularAt a W x) :
    HasLineDerivAt ℝ (fun y => g (H y) (V y) (W y))
      (g (H x) (coordinateD (christoffel g) H a V x) (W x) +
       g (H x) (V x) (coordinateD (christoffel g) H a W x)) x a := by
  have hd := (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he := line_apply (line_apply (line_comp hH.has hd) hV.has) hW.has
  simp only [Function.comp_apply,_root_.add_apply,hg.compatible hx] at he
  simp only [coordinateD,map_add,_root_.add_apply]
  convert! he using 1
  abel

end Curvature.AlongMap
