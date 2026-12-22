import Curvature.Optical.ClosedData.Curvature.Value
import Curvature.Optical.CutAmbient.Vacuum
import Curvature.Geometry.MetricExtension

/-!
# Vacuum curvature at both ends of a closed normal product

A local regular metric suffices for the curvature symmetries.
Only on the original cylinder does the representative have to solve
the field equation. This follows there by density from the interior.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open Chart (Form)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M)
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => ℝ × E

theorem metricIn_germ (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) :
    ∃ (W : Set D) (G : D → Form D), coords χ p ∈ W ∧ Chart.IsMetricOn G W ∧
      EqOn G (d.metricIn χ) (cylinder a c E ∩ W) := by
  obtain ⟨g,U,ho,hm,hg,he⟩ := d.metricIn_ext hχ hp hx
  let V := U ∩ Prod.snd ⁻¹' χ.target
  have hv : IsOpen V := ho.inter (χ.open_target.preimage continuous_snd)
  have hz : coords χ p ∈ cylinder a c E ∩ V :=
    ⟨mem hp.1,hm,χ.map_source hx⟩
  have hsymm (z : D) (h : z ∈ cylinder a c E ∩ V) (x y : D) : g z x y = g z y x := by
    have hh := d.metricIn_symm hχ (p := (z.1,χ.symm z.2)) (mem h.1.1)
      (χ.map_target h.2.2) x y
    have hz' : coords χ (z.1,χ.symm z.2) = z := Prod.ext rfl (χ.right_inv h.2.2)
    rw [hz'] at hh
    rw [he ⟨h.1,h.2.1⟩]
    exact hh
  have hi : (g (coords χ p)).IsInvertible := by
    rw [he ⟨hz.1,hm⟩]
    exact d.metricIn_invertible hχ hp hx
  obtain ⟨W,G,hw,hv',hG,hg',_⟩ :=
    Chart.exists_metric_extension hv hz (hg.mono inter_subset_left) hsymm hi
  exact ⟨W,G,hw,hG,fun z h => (hg' h).trans (he ⟨h.1,(hv' h.2).1⟩)⟩

theorem curvatureIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) :
    Coarea.ExtendsAt ∞ (cylinder a c E) (coords χ p) (d.curvatureIn χ) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨W,g,hm,hg,he⟩ := d.metricIn_germ hχ hp hx
  exact ⟨Chart.curvature g,W,hg.isOpen,hm,hg.smooth_curvature,
    fun _ hz => (d.curvatureIn_eq hz hg he).symm⟩

theorem tensorIn_weyl (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ cylinder a c M)
    (hx : p.2 ∈ χ.source) {L : D ≃ₗ[ℝ] Dual ℝ D}
    (hL : L.toLinearMap = (d.metricIn χ (coords χ p)).toBilinForm)
    {b : Basis Slot ℝ D} (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    Bel.IsWeyl L (d.tensorIn χ (coords χ p)) := by
  obtain ⟨W,g,hm,hg,he⟩ := d.metricIn_germ hχ hp hx
  exact d.weyl_of_ricci ⟨mem hp.1,hm⟩ hg he hL hb
    (d.ricci_eq_zero hχ hp hx hg.isOpen hm hg he)

end Curvature.Optical.ClosedData
