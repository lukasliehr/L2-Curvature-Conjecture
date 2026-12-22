import Curvature.Optical.CutAmbient.Closed
import Curvature.Optical.CutAmbient.Open

/-!
# Ambient geometry at an optical point

For `st:ff098-1:ambient`, `Negative.ambient_box` and
`ClosedData.ambient_box` give product neighbourhoods with the same
smooth fields. On the part of a closed slab in such a neighbourhood,
we identify the full ambient Christoffel symbols and the original
optical vector fields and recover the vacuum equation, through both caps.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData.InBox

open NormalFoliation Chart CutAmbient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} {d : ClosedData a c E M}
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M} {z : ℝ × E}
    {D : Box E} (h : d.InBox χ D)

local notation "S" => 𝓘(ℝ,E)

include h

theorem domain : D.domain χ ∩ cylinder a c M ⊆ d.domain := by
  intro p hp
  have hh := (h.target (coords χ p) ⟨hp.1.1,hp.1.2.2⟩).2
  simp only [coords,χ.left_inv hp.1.2.1,Prod.mk.eta] at hh
  exact ⟨hp.2,hh⟩

theorem ambient : EqOn D.g (d.metricIn χ) (cylinder a c E ∩ D.W) := by
  intro z hz
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [D.block.block _ hz.2,h.lapse hz,h.spatial hz,metricIn_apply]

theorem christoffel_eq (hz : z ∈ cylinder a c E ∩ D.W) :
    christoffel D.g z = d.Γ χ z :=
  (d.Γ_eq D.isOpen hz D.block.ambient.smooth h.ambient).symm

theorem vacuum (hz : z ∈ cylinder a c E ∩ D.W) : ricci D.g z = 0 := by
  have hy := (h.target _ hz.2).1
  have he : coords χ (z.1,χ.symm z.2) = z := Prod.ext rfl (χ.right_inv hy)
  have H := d.ricci_eq_zero (p := (z.1,χ.symm z.2)) h.chart (mem hz.1.1)
    (χ.map_target hy) D.isOpen (by rw [he]; exact hz.2) D.block.ambient h.ambient
  rwa [he] at H

/-- All components are taken in one spatial chart. No derivatives in the
normal direction to the slab are discarded. -/
theorem values (hz : z ∈ cylinder a c E ∩ D.W) :
    D.TU z = d.TUIn χ z ∧ D.b z = d.bIn χ z ∧ D.V z = d.VIn χ z ∧
      D.T z = d.TIn χ z ∧ D.L z = d.LIn χ z ∧ D.B z = d.BIn χ z ∧
      Real.log (D.b z) = Real.log (d.bIn χ z) := by
  have hd := d.phase_fderiv_eq D.isOpen hz D.smooth h.phase
  have ht : D.TU z = d.TUIn χ z := by rw [Box.TU,h.lapse hz,hd]; rfl
  have hb : D.b z = d.bIn χ z := by rw [Box.b,ht]; rfl
  have hv : D.V z = d.VIn χ z := by
    rw [Box.V,hb,grad,h.spatial hz,spatialD,hd]
    rfl
  refine ⟨ht,hb,hv,?_,?_,?_,congrArg Real.log hb⟩
  · rw [Box.T,h.lapse hz]; rfl
  · rw [Box.L,h.lapse hz,hv]; rfl
  · rw [Box.B,h.lapse hz,hv]; rfl

theorem fields (hp : p ∈ D.domain χ ∩ cylinder a c M) :
    let e := fun v : ℝ × TangentSpace S p.2 => (v.1,mfderiv S S χ p.2 v.2)
    D.b (coords χ p) = d.b p ∧ space (D.V (coords χ p)) = e (d.V p) ∧
      D.L (coords χ p) = e (d.L p) ∧ D.B (coords χ p) = e (d.B p) ∧
      Real.log (D.b (coords χ p)) = Real.log (d.b p) := by
  have hx := hp.1.2.1
  have ho := h.domain hp
  obtain ⟨_,hb,hv,_,hl,hB,_⟩ := h.values (z := coords χ p) ⟨mem hp.2.1,hp.1.1,hp.1.2.2⟩
  rw [d.bIn_eq h.chart ho hx] at hb
  rw [d.VIn_eq h.chart ho hx] at hv
  refine ⟨hb,by rw [hv]; rfl,?_,?_,congrArg Real.log hb⟩
  · rw [hl,LIn,d.lapseIn_eq hx,d.VIn_eq h.chart ho hx]
    simp [L,T,V]
    rfl
  · rw [hB,BIn,d.lapseIn_eq hx,d.VIn_eq h.chart ho hx]
    simp [B,T,V]
    rfl

end Curvature.Optical.ClosedData.InBox
