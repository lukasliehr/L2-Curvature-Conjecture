import Curvature.Optical.ClosedData.Coordinates
import Curvature.Optical.ClosedData.Germs
import Curvature.Geometry.NormalWave.Coordinates

/-!
# Time and spatial derivatives in a closed chart

For `st:x3-098:closed-optical-data`, restricting the same ambient
differential to the time and space directions gives respectively the
within time derivative and the ordinary derivative on the spatial slice.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {z : ℝ × E}

theorem slice_fderiv (ht : z.1 ∈ Icc a c)
    (hf : DifferentiableWithinAt ℝ f (cylinder a c E) z) :
    HasFDerivAt (fun y => f (z.1,y))
      ((fderivWithin ℝ f (cylinder a c E) z).comp (spaceL E)) z.2 := by
  have he : HasFDerivAt (fun y => (z.1,y)) (spaceL E) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
  have hm : MapsTo (fun y => (z.1,y)) univ (cylinder a c E) := fun _ _ => mem ht
  exact (hf.hasFDerivWithinAt.comp z.2 he.hasFDerivWithinAt hm).hasFDerivAt univ_mem

theorem time_derivative (hf : DifferentiableWithinAt ℝ f (cylinder a c E) z) :
    HasDerivWithinAt (fun t => f (t,z.2)) (fderivWithin ℝ f (cylinder a c E) z (1,0))
      (Icc a c) z.1 := by
  have he : HasDerivAt (fun t => (t,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt z.1 he.hasDerivWithinAt fun _ ht => mem ht

variable [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] (d : ClosedData a c E M)
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

theorem lapseIn_eq (hx : p.2 ∈ χ.source) : d.ambient.lapseIn χ (coords χ p) = d.ambient.n p := by
  simp only [Data.lapseIn,coords,χ.left_inv hx]

theorem dUIn_has (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    DifferentiableWithinAt ℝ (scalar χ d.U) (cylinder a c E) (coords χ p) :=
  ((d.phase_ext χ hχ p hp hx).regular (mem hp.1.1)).differentiableWithinAt (by simp)

theorem TUIn_eq (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    d.TUIn χ (coords χ p) = d.TU p := by
  have h := (time_derivative (d.dUIn_has hχ hp hx)).derivWithin (uniqueDiffOn_Icc d.lt _ hp.1.1)
  simp only [scalar,coords,χ.left_inv hx] at h
  rw [TUIn,TU,d.lapseIn_eq hx,h]
  rfl

theorem bIn_eq (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    d.bIn χ (coords χ p) = d.b p := by rw [bIn,b,d.TUIn_eq hχ hp hx]

theorem gradientIn_eq (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    d.gradientIn χ (coords χ p) = mfderiv S S χ p.2 (d.gradU p) := by
  let u := fun x => d.U (p.1,x)
  have hs : HasFDerivAt (u ∘ χ.symm) ((d.dUIn χ (coords χ p)).comp (spaceL E)) (χ p.2) :=
    slice_fderiv (z := coords χ p) hp.1.1 (d.dUIn_has hχ hp hx)
  have hd : MDifferentiableAt S R u p.2 := by
    refine (hs.differentiableAt.mdifferentiableAt.comp p.2
      ((contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [χ.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply,χ.left_inv hy]
  have H := (d.riemannian p.1 hp.1.1).toSmoothMetric.scalarGradient_coords hχ hx hd
  rw [vectorCoords_apply hχ hx,Chart.scalarGradient,hs.fderiv] at H
  exact H.symm

theorem VIn_eq (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    d.VIn χ (coords χ p) = mfderiv S S χ p.2 (d.V p).2 := by
  rw [VIn,d.bIn_eq hχ hp hx,d.gradientIn_eq hχ hp hx,V]
  exact (map_smul (mfderiv S S χ p.2) _ _).symm

end Curvature.Optical.ClosedData
