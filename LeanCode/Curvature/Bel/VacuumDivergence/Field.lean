import Curvature.Bel.VacuumDivergence.Polynomial
import Curvature.Bel.QField
import Curvature.Tensor.Derivative.Inverse

/-!
# Smooth Maxwell expression for a Weyl field

For Theorem 19.17 (`sc:bel:vacuum-divergence`), evaluate in any
basis. The formula is independent of the orientation, so no derivatives
of orientation choices or of necessarily local Lorentz frames occur.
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

theorem inverse_components (hg : IsLorentzian I g) (e : Basis Slot ℝ (TangentSpace I p)) :
    Matrix.of (fun i j => components e 2 0 (hg.inverseTensorField p) (![i,j],Fin.elim0)) =
      (Matrix.of fun i j => hg.flat p (e i) (e j))⁻¹ := by
  ext i j
  rw [Matrix.of_apply,SmoothMetric.inverseTensorField,inverseTensor_components _ _ _ (hg.symm p)]
  rfl

theorem lower_components (hg : IsLorentzian I g) (e : Basis Slot ℝ (TangentSpace I p)) :
    Matrix.of (fun i j => components e 0 2 (ofFormField g p) (Fin.elim0,![i,j])) =
      Matrix.of (fun i j => hg.flat p (e i) (e j)) := by
  ext i j
  rw [Matrix.of_apply,metric_components]
  rfl

theorem QField_expression (o : SpaceOrientation M) (hF : IsWeylFieldOn hg F U)
    (hp : p ∈ U) (e : Basis Slot ℝ (TangentSpace I p)) :
    entries e (QField hg o F p) = expression
      (Matrix.of fun i j => components e 0 2 (ofFormField g p) (Fin.elim0,![i,j]))
      (Matrix.of fun i j => components e 2 0 (hg.inverseTensorField p) (![i,j],Fin.elim0))
      (entries e (F p)) (entries e (F p)) := by
  letI := tangent_finite I p
  obtain ⟨b,hb⟩ := lorentz_frame hg (by simp [Model,Slot]) p
  have he : Observer.LorentzFrame (hg.flat p).toLinearMap b 0 := hb
  rw [QField,Q_eq_bilinear (hF.weyl p hp) he,lower_components hg,inverse_components hg]
  exact entries_bilinear e (L := hg.flat p) (hg.symm p) _ _

theorem QField_regular (o : SpaceOrientation M) (hF : IsWeylFieldOn hg F U) :
    RegularOn Bel.basis ∞ (QField hg o F) U := by
  intro χ hχ A B
  rw [show A = Fin.elim0 from Subsingleton.elim _ _,
    show B = ![B 0,B 1,B 2,B 3] by funext i; fin_cases i <;> rfl]
  let S := χ.target ∩ χ.symm ⁻¹' U
  let G (x : Model) := Matrix.of fun i j =>
    inChart Bel.basis χ (ofFormField g) Fin.elim0 ![i,j] x
  let H (x : Model) := Matrix.of fun i j =>
    inChart Bel.basis χ hg.inverseTensorField ![i,j] Fin.elim0 x
  let R (x : Model) : Components := fun a b c d => inChart Bel.basis χ F Fin.elim0 ![a,b,c,d] x
  have hG (i j) : ContDiffOn ℝ ∞ (fun x => G x i j) S :=
    (smooth_metric hg.toSmoothMetric Bel.basis χ hχ Fin.elim0 ![i,j]).mono
      (fun _ hx => ⟨hx.1,mem_univ _⟩)
  have hH (i j) : ContDiffOn ℝ ∞ (fun x => H x i j) S :=
    (hg.smooth_inverseTensorField Bel.basis χ hχ ![i,j] Fin.elim0).mono
      (fun _ hx => ⟨hx.1,mem_univ _⟩)
  have hR (a b c d) : ContDiffOn ℝ ∞ (fun x => R x a b c d) S :=
    hF.smooth χ hχ Fin.elim0 ![a,b,c,d]
  refine (smooth_expression hG hH hR hR (B 0) (B 1) (B 2) (B 3)).congr ?_
  intro x hx
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx.1
  have hu : p ∈ U := by
    have hh : χ.symm (χ p) ∈ U := hx.2
    rwa [χ.left_inv hp] at hh
  simp only [G,H,R,inChart_apply Bel.basis hχ hp]
  exact congrArg (fun A : Components => A (B 0) (B 1) (B 2) (B 3))
    (QField_expression o hF hu (Atlas.coordinateBasis hχ hp Bel.basis))

end Curvature.Bel.VacuumDivergence
