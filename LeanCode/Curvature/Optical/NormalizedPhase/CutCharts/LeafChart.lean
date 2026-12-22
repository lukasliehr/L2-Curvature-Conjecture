import Curvature.Optical.NormalizedPhase.CutCharts
import Curvature.Optical.ShortNull.Leaf

/-!
# The spatial leaf chart in the short null setting

For `st:fd119-1:cut-charts`. The chart `Φ_t⁻¹` of a normalized phase is a leaf chart of constant 2
for `U(t,·,ω)` in the sense of `st:short-null:setting`, on the slice `(ℝ³,g(t))`.
-/

open Filter Set Manifold Module Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.NormalizedPhase
open Angular (Sphere Space)
open NormalData (Event Family Ψ)
open Heat.Plane (X)

variable {θ : Sphere} {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family}
    {Θ : ℝ × PhaseSpace θ → Space} {r s t : ℝ}

/-- The leaf chart `(v,y) ↦ Φ_t⁻¹(v,y)` of constant 2 for `U(t,·,ω)`. -/
theorem exists_leafChart (hΘ : SliceDiffeo I (fun p : Event => Ψ U p.1 θ p.2) Θ)
    (a : AngularBasis θ) (hJ : Icc r s ⊆ I) (hb : SliceComparable P Θ r s) (ht : t ∈ Icc r s) :
    ∃ Φ : ShortNull.LeafChart 𝓘(ℝ,Space) (fun x => P.h (t,x)) (fun x => U (t,x,θ)) 2,
      ∀ z, Φ.map z = Θ (t,label a z) := by
  obtain ⟨e,h₁,h₂,h₃⟩ := leaf_chart hΘ a hJ hb ht
  refine ⟨⟨P.slice_riemannian (hJ ht),one_le_two,e,h₂,fun z w => ?_⟩,h₁⟩
  rw [mfderiv_eq_fderiv]
  exact h₃ z w

end Curvature.Optical.NormalizedPhase
