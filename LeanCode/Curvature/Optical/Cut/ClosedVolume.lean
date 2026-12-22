import Curvature.Optical.Cut.Volume
import Curvature.Optical.ClosedData.Volume

/-!
# Smooth normalized four-volume across the caps

For `st:ff098-1:cut`, the four-form is prescribed only on the
physical side. Every positive local formula represents the same
intrinsic alternating form, hence the formulas agree on overlaps.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation OrientedVolume Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace CutAmbient.Box

variable (D : Box E) (b : Basis Slot ℝ (ℝ × E))

def volume (z : ℝ × E) : AlternatingMap ℝ (ℝ × E) ℝ Slot :=
  Chart.basisDensity b (D.g z) • b.det

theorem volume_smooth {X : Slot → ℝ × E → ℝ × E}
    (hX : ∀ i, ContDiffOn ℝ ∞ (X i) D.W) :
    ContDiffOn ℝ ∞ (fun z => D.volume b z (fun i => X i z)) D.W :=
  component_smooth b D.block.ambient hX

theorem volume_frame {z : ℝ × E} (hz : z ∈ D.W) {e : Basis Slot ℝ (ℝ × E)}
    (he : Observer.LorentzFrame (D.g z).toBilinForm e 0)
    (ho : e.orientation = b.orientation) : D.volume b z e = 1 := by
  let L := (D.g z).toBilinForm.toDual
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B :=
      (D.g z).toBilinForm) (finBasis ℝ (ℝ × E))).mpr
      (Chart.gram_det_ne_zero (D.block.ambient.invertible _ hz) _))
  change Bel.volumeIn L b e = 1
  rw [← Bel.volume_eq L (rfl : b.orientation = b.orientation),
    Bel.volume_frame (L := L) he ho,Basis.det_self]

end CutAmbient.Box

namespace ClosedData

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {D : CutAmbient.Box E}

local notation "S" => 𝓘(ℝ,E)

theorem volume_in_box (o : d.Oriented) (h : d.InBox χ D)
    (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) (hz : coords χ p ∈ D.W)
    (ho : (timeFirst (coordinateBasis h.chart hx o.basis)).orientation = o.fibre p)
    (v : Slot → ℝ × TangentSpace S p.2) :
    d.volume o p hp v = D.volume (timeFirst o.basis) (coords χ p)
      (fun i => ((v i).1,differential h.chart hx (v i).2)) := by
  let L := (LinearEquiv.refl ℝ ℝ).prodCongr (differential h.chart hx).toLinearEquiv
  have hb : ((timeFirst o.basis).map L.symm).orientation = o.fibre p := by
    rw [map_timeFirst]
    exact ho
  have hg (x y) : d.flat p hp x y = D.g (coords χ p) (L x) (L y) := by
    rw [h.ambient ⟨mem hp.1.1,hz⟩]
    exact d.flat_coordinates h.chart hp hx x y
  exact CutAmbient.component_eq (g := D.g) (z := coords χ p)
    (X := fun i _ => L (v i)) _ L hb hg v (fun _ => rfl)

theorem local_volume (o : d.Oriented) (hp : p ∈ d.domain) :
    ∃ (χ : OpenPartialHomeomorph M E) (D : CutAmbient.Box E) (h : d.InBox χ D),
      p ∈ D.domain χ ∧ ∀ᶠ q in 𝓝[d.domain] p,
        ∃ (hq : q ∈ d.domain) (hx : q.2 ∈ χ.source), coords χ q ∈ D.W ∧
          ∀ v : Slot → ℝ × TangentSpace S q.2, d.volume o q hq v =
            D.volume (timeFirst o.basis) (coords χ q)
              (fun i => ((v i).1,differential h.chart hx (v i).2)) := by
  obtain ⟨χ,hχ,hs⟩ := o.local_positive p hp
  obtain ⟨hx,_⟩ := hs.self_of_nhdsWithin hp
  obtain ⟨D,hz,h⟩ := d.ambient_box hχ hp hx
  have hm := D.mem_domain hx hz
  refine ⟨χ,D,h,hm,?_⟩
  filter_upwards [self_mem_nhdsWithin,hs,mem_nhdsWithin_of_mem_nhds
    ((D.open_domain χ).mem_nhds hm)] with q hq hq' hy
  obtain ⟨hy',ho⟩ := hq'
  have hw : coords χ q ∈ D.W := ⟨hy.1,hy.2.2⟩
  exact ⟨hq,hy',hw,d.volume_in_box o h hq hy' hw ho⟩

end ClosedData
end Curvature.Optical
