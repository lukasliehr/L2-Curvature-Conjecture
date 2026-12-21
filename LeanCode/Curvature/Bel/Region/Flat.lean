import Curvature.Bel.OtherTraces.Flat
import Curvature.Bel.ObserverFrame
import Curvature.Bel.BoundaryAlgebra

/-!
# Lorentz fibres in the product chart

For `st:fd021-1:phase` and `st:fd021-1:vacuum-current`, the ambient
tangent space at a cap is still the full product vector space. The
positive orientation is the one of the time-first coordinate basis.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region

theorem dimension : finrank ℝ ChartPoint = 4 := by
  rw [Einstein.spacetime.toLinearEquiv.finrank_eq]
  simp [Einstein.X,Sobolev.Domain]

variable (R : Region) {p : ChartPoint}


theorem flat_density (hp : p ∈ R.O) :
    Real.sqrt |(LinearMap.BilinForm.toMatrix basis (R.flat hp).toLinearMap).det| = R.density p := by
  have he : LinearMap.BilinForm.toMatrix basis (R.flat hp).toLinearMap =
      Chart.gram (R.g p) basis := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Chart.gram_apply]; rfl
  rw [he]; rfl

theorem adapted (hp : p ∈ R.O) :
    ∃ e : Basis Slot ℝ ChartPoint, Observer.LorentzFrame (R.flat hp).toLinearMap e 0 ∧
      e 0 = R.T p ∧ e.orientation = basis.orientation := by
  obtain ⟨_,hb⟩ := R.frame p hp
  obtain ⟨_,ht,hb'⟩ := hb.adapt (R.symm hp) (R.unit p hp)
  obtain ⟨e,he,_,h,h₀⟩ := orient_frame hb' basis.orientation
  exact ⟨e,h,he.trans ht,h₀⟩

end Curvature.Bel.Region
