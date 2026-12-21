import Curvature.Bel.VacuumDivergence.Field

/-!
# Covariant derivative of the Bel–Robinson field

Theorem 19.17 (`sc:bel:vacuum-divergence`). All components travel
in a common frame parallel to first order. The derivative acts on
both curvature factors with their full complement of indices.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bel.VacuumDivergence
open Tensor

local notation "I" => 𝓘(ℝ,Model)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold I ∞ M] {g : BilinearField I M} {p : M}
    {hg : IsLorentzian I g} {U : Set M} {F : Field Model M 0 4}

theorem covAlong_Q (o : SpaceOrientation M) (hF : IsWeylFieldOn hg F U)
    (hp : p ∈ U) (X : TangentField Model M) :
    letI := tangent_finite I p
    let D := covAlong Bel.basis hg.toSmoothMetric X F p
    covAlong Bel.basis hg.toSmoothMetric X (QField hg o F) p =
      bilinear (hg.flat p) D (F p) + bilinear (hg.flat p) (F p) D := by
  letI := tangent_finite I p
  let e := preferred Bel.basis p
  let G (t : ℝ) : Mat := Matrix.of fun i j =>
    movingEntries Bel.basis g X p (ofFormField g) Fin.elim0 ![i,j] t
  let H (t : ℝ) : Mat := Matrix.of fun i j =>
    movingEntries Bel.basis g X p hg.inverseTensorField ![i,j] Fin.elim0 t
  let R (t : ℝ) : Components := fun a b c d =>
    movingEntries Bel.basis g X p F Fin.elim0 ![a,b,c,d] t
  let D := covAlong Bel.basis hg.toSmoothMetric X F p
  have hG (i j) : HasDerivAt (fun t => G t i j) 0 0 := by
    have hh := moving_derivative hg.toSmoothMetric X isOpen_univ (mem_univ p)
      (smooth_metric hg.toSmoothMetric Bel.basis) Fin.elim0 ![i,j]
    rw [covAlong,covAt_metric,map_zero,Pi.zero_apply] at hh
    exact hh
  have hH (i j) : HasDerivAt (fun t => H t i j) 0 0 := by
    have hh := moving_derivative hg.toSmoothMetric X isOpen_univ (mem_univ p)
      (hg.smooth_inverseTensorField Bel.basis) ![i,j] Fin.elim0
    rw [covAlong_inverse,map_zero,Pi.zero_apply] at hh
    exact hh
  have hR (a b c d) : HasDerivAt (fun t => R t a b c d) (entries e D a b c d) 0 :=
    moving_derivative hg.toSmoothMetric X hF.isOpen hp hF.smooth Fin.elim0 ![a,b,c,d]
  have eg : G 0 = Matrix.of fun i j => hg.flat p (e i) (e j) := by
    simp only [G,moving_zero]
    exact lower_components hg e
  have eh : H 0 = (Matrix.of fun i j => hg.flat p (e i) (e j))⁻¹ := by
    simp only [H,moving_zero]
    exact inverse_components hg e
  have er : R 0 = entries e (F p) := by
    funext a b c d
    exact moving_zero _ _ _ _ _ _ _
  refine entries_ext e fun a b c d => ?_
  have hd := expression_derivative hG hH hR hR a b c d
  rw [eg,eh,er] at hd
  rw [entries_add,entries_bilinear e (L := hg.flat p) (hg.symm p),
    entries_bilinear e (L := hg.flat p) (hg.symm p)]
  refine (moving_derivative hg.toSmoothMetric X hF.isOpen hp (QField_regular o hF)
    Fin.elim0 ![a,b,c,d]).unique (hd.congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis Bel.basis g X hF.isOpen hp] with t ht
  obtain ⟨q,hq,B,_,he⟩ := ht
  simp only [G,H,R,he]
  exact congrArg (fun A : Components => A a b c d) (QField_expression o hF hq B)

theorem derivative_Q (o : SpaceOrientation M) (hF : IsWeylFieldOn hg F U)
    (hp : p ∈ U) (v : TangentSpace I p) :
    letI := tangent_finite I p
    let D := Tensor.insert 0 v (covariantDerivative Bel.basis hg.toSmoothMetric F p)
    Tensor.insert 0 v (covariantDerivative Bel.basis hg.toSmoothMetric (QField hg o F) p) =
      bilinear (hg.flat p) D (F p) + bilinear (hg.flat p) (F p) D := by
  classical
  letI := tangent_finite I p
  simpa only [covAlong,Pi.single_eq_same,covariantDerivative_insert] using
    covAlong_Q o hF hp (Pi.single p v)

end Curvature.Bel.VacuumDivergence
