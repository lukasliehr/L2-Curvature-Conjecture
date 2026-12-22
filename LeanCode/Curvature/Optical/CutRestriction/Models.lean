import Curvature.Optical.CutRestriction.Connection
import Curvature.Optical.CutRestriction.Directions
import Curvature.Optical.ClosedData.Projection

/-!
# Screen coordinates in both optical models

The two coordinate fields of the free variables span the physical
screen at every point of the relative chart. The affine cut inclusion
gives the ambient tangent map in those same coordinates.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation Atlas CutAmbient CutLevel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : Box E} {χ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

namespace Negative

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {t : I} {v : ℝ} {q : I × M}

theorem InBox.screen_iff (h : f.InBox t χ D) (hq : q ∈ (box t χ).source)
    (hz : box t χ q ∈ D.W) (w : TangentSpace A q) :
    w ∈ (f.screen.fibre q).plane ↔
      (differential (box_atlas t h.chart) hq w).1 = 0 ∧
        fderiv ℝ D.U (box t χ q) (differential (box_atlas t h.chart) hq w) = 0 := by
  have hp := h.domain (q := q) ⟨hz.1,hq.2,hz.2⟩
  have hd := (f.smooth.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have he := mfderiv_comp_of_eq hd
    ((contMDiffAt_symm_of_mem_maximalAtlas (box_atlas t h.chart)
      ((box t χ).map_source hq)).mdifferentiableAt (by simp)) ((box t χ).left_inv hq)
  rw [mfderiv_eq_fderiv,(box t χ).left_inv hq] at he
  have h₁ : (differential (box_atlas t h.chart) hq w).1 = (w : ℝ × E).1 :=
    by rw [box_deriv t h.chart hq]
  have h₂ : fderiv ℝ D.U (box t χ q) (differential (box_atlas t h.chart) hq w) =
      mvfderiv A f.U q w := by
    rw [h.phase, he]
    exact congrArg (mvfderiv A f.U q) ((differential (box_atlas t h.chart) hq).symm_apply_apply w)
  rw [f.screen_iff hp,Phase.clock_derivative,h₁,h₂]

theorem InBox.screen_span (h : f.InBox t χ D) (hq : q ∈ (box t χ).source)
    (B : (f.cutLevel t).Coordinates D) (hz : box t χ q ∈ B.chart.source)
    (b : Basis (Fin 2) ℝ Plane) (w : TangentSpace A q) :
    w ∈ (f.screen.fibre q).plane ↔ differential (box_atlas t h.chart) hq w ∈
      Submodule.span ℝ (Set.range fun i => B.directions (box t χ q) (b i)) := by
  rw [h.screen_iff hq (B.sub hz),B.span hz]

def realization (p : (f.cutLevel t).level v) {X : (f.cutLevel t).ChartAt}
    (hx : p.val ∈ X.chart.source) (hy : X.chart p.val ∈ D.Y)
    (h : f.InBox t X.chart D) (H : (f.cutLevel t).Patch t X D) :
    (f.cutLevel t).Realization t X D (f.cutLift t p) := by
  have hp : (t,p.val) ∈ (box t X.chart).source := by
    rw [box_source]; exact ⟨mem_univ _,hx⟩
  refine ⟨H,hx,hy,(differential (box_atlas t X.smooth) hp).toLinearEquiv,?_,?_⟩
  · intro u w
    rw [h.ambient]
    exact (by
      rw [coefficients_apply (box_atlas t X.smooth) hp,ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply] :
        a.metric (t,p.val) u w = coefficients (box t X.chart) a.metric (box t X.chart (t,p.val))
          (differential (box_atlas t X.smooth) hp u) (differential (box_atlas t X.smooth) hp w))
  · intro u
    rw [f.cutLift_apply]
    exact box_deriv t X.smooth hp _

end Negative

namespace ClosedData

variable {a c t v : ℝ} {d : ClosedData a c E M} {ht : t ∈ Icc a c} {q : ℝ × M}

theorem InBox.screen_iff (h : d.InBox χ D) (hq : q ∈ d.domain) (hx : q.2 ∈ χ.source)
    (hz : coords χ q ∈ D.W) (w : ℝ × E) :
    w ∈ (d.screenIn h.chart hq hx).plane ↔ w.1 = 0 ∧ fderiv ℝ D.U (coords χ q) w = 0 := by
  rw [d.screenIn_iff,d.phase_fderiv_eq D.isOpen ⟨mem hq.1.1,hz⟩ D.smooth h.phase]

theorem InBox.screen_span (h : d.InBox χ D) (hq : q ∈ d.domain) (hx : q.2 ∈ χ.source)
    (B : (d.cutLevel ht).Coordinates D) (hz : coords χ q ∈ B.chart.source)
    (b : Basis (Fin 2) ℝ Plane) (w : ℝ × E) :
    w ∈ (d.screenIn h.chart hq hx).plane ↔ w ∈
      Submodule.span ℝ (Set.range fun i => B.directions (coords χ q) (b i)) := by
  rw [h.screen_iff hq hx (B.sub hz),B.span hz]

def realization (p : (d.cutLevel ht).level v) {X : (d.cutLevel ht).ChartAt}
    (hx : p.val ∈ X.chart.source) (hy : X.chart p.val ∈ D.Y)
    (h : d.InBox X.chart D) (H : (d.cutLevel ht).Patch t X D) :
    (d.cutLevel ht).Realization t X D (d.cutLift ht p) where
  patch := H
  source := hx
  mem := hy
  linear := ClosedData.linear X.smooth hx
  metric u w := by
    rw [h.ambient (show (t,X.chart p.val) ∈ cylinder a c E ∩ D.W from
      ⟨mem ht,H.time,hy⟩)]
    exact d.flat_coordinates X.smooth (d.cut_mem ht p) hx u w
  lift w := rfl

def realizationIn (p : (d.cutLevel ht).level v) {X : (d.cutLevel ht).ChartAt}
    (hx : p.val ∈ X.chart.source) (hy : X.chart p.val ∈ D.Y)
    (h : d.InBox X.chart D) (H : (d.cutLevel ht).Patch t X D) :
    (d.cutLevel ht).Realization t X D (d.cutLiftIn ht p X.smooth hx) where
  patch := H
  source := hx
  mem := hy
  linear := LinearEquiv.refl ℝ (ℝ × E)
  metric u w := by
    rw [h.ambient (show (t,X.chart p.val) ∈ cylinder a c E ∩ D.W from
      ⟨mem ht,H.time,hy⟩)]
    rfl
  lift w := rfl

end ClosedData
end Curvature.Optical
