import Curvature.Calculus.CoordinateProducts.Polynomial
import Curvature.Measure.Mollifier.Weak

/-!
# Coordinate products on a face

Part 20, `st:fm208-1:coordinate-products`. The open-set formulas are
`leibniz` and `polynomial_bound`. At any point of the closure the
coordinate functions can have separate local extensions. The estimate
holds for the derivatives of every such choice.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Curvature.CoordinateProducts
open Sobolev Mixed

variable {d m : ℕ} {U : Set (Domain d)} {x : Domain d}
    {ι : Type*} [Finite ι] {f g : ι → Domain d → ℝ} {B : ℝ} {α : MultiIndex d}

/-- Extend the coordinate bounds themselves to the face, so the interior
polynomial calculation applies with precisely the same constant. -/
theorem polynomial_face (hU : IsOpen U) (hx : x ∈ closure U)
    (hg : ∀ i, ContDiffAt ℝ m (g i) x) (he : ∀ i, g i =ᶠ[𝓝[U] x] f i)
    (hB : 0 ≤ B)
    (hb : ∀ y ∈ U, ∀ i γ, (∑ j, γ j) ≤ m → |derivs axis γ (f i) y| ≤ B)
    (P : MvPolynomial ι ℝ) (hα : (∑ j, α j) ≤ m) :
    |derivs axis α (fun y => MvPolynomial.eval (fun i => g i y) P) x| ≤
      bound P B (∑ j, α j) := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hs : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ m (g i) y :=
    eventually_all.mpr fun i => (hg i).eventually (by simp)
  obtain ⟨W, hw, ho, hxW⟩ := mem_nhds_iff.mp hs
  have hwg (i) : ContDiffOn ℝ m (g i) W := fun y hy => (hw hy i).contDiffWithinAt
  refine polynomial_bound ho hxW hwg hB ?_ P hα
  intro i γ hγ
  have hc : ContinuousAt (derivs axis γ (g i)) x :=
    (regular ho (hwg i) (k := 0) (α := γ) (by simpa using hγ)).continuousOn.continuousAt
      (ho.mem_nhds hxW)
  apply le_of_tendsto (hc.abs.continuousWithinAt (s := U)).tendsto
  obtain ⟨V, hv, hV, hxV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (he i))
  have eq : EqOn (g i) (f i) (V ∩ U) := fun _ hy => hv hy.1 hy.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), self_mem_nhdsWithin] with y hy hyU
  have heq := eq.eventuallyEq_of_mem ((hV.inter hU).mem_nhds ⟨hy, hyU⟩)
  change |derivs axis γ (g i) y| ≤ B
  rw [derivs, (directional_congr heq _).self_of_nhds]
  exact hb y hyU i γ hγ

end Curvature.CoordinateProducts
