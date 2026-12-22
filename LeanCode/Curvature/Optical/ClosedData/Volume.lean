import Curvature.Optical.ClosedData.Volume.Basis
import Curvature.Optical.ClosedData.Intrinsic

/-!
# Oriented spacetime volume along the closed slab

For `st:x3-098:closed-optical-data` and `st:fd096-1:frame-evolution`
both the normalization and the local formula include the time faces.
The input basis can have either sign in the chosen coordinates.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation OrientedVolume Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M)
    {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)

def volume (o : d.Oriented) (p : ℝ × M) (hp : p ∈ d.domain) :=
  Bel.volume (d.flat p hp) (o.fibre p)

theorem volume_chart (o : d.Oriented) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source)
    (ho : (timeFirst (coordinateBasis hχ hx o.basis)).orientation = o.fibre p)
    (u v : TangentSpace S p.2) :
    d.volume o p hp ![d.T p,d.V p,(0,u),(0,v)] =
      Real.sqrt |(Matrix.of fun i j => d.metricIn χ (coords χ p)
        (timeFirst o.basis i) (timeFirst o.basis j)).det| *
        (timeFirst o.basis).det ![d.TIn χ (coords χ p),(0,d.VIn χ (coords χ p)),
          (0,differential hχ hx u),(0,differential hχ hx v)] := by
  let L := (LinearEquiv.refl ℝ ℝ).prodCongr (differential hχ hx).toLinearEquiv
  have hb : ((timeFirst o.basis).map L.symm).orientation = o.fibre p := by
    rw [map_timeFirst]
    exact ho
  have he : L ∘ ![d.T p,d.V p,(0,u),(0,v)] =
      ![d.TIn χ (coords χ p),(0,d.VIn χ (coords χ p)),
          (0,differential hχ hx u),(0,differential hχ hx v)] := by
    funext i
    fin_cases i
    · change ((d.ambient.n p)⁻¹,differential hχ hx 0) = d.TIn χ (coords χ p)
      rw [TIn,d.lapseIn_eq hx,map_zero]
    · change (0,differential hχ hx (d.V p).2) = (0,d.VIn χ (coords χ p))
      rw [d.VIn_eq hχ hp hx]
      rfl
    · rfl
    · rfl
  rw [volume,volume_map (d.flat p hp) L _ hb
    (fun x y => d.metricIn χ (coords χ p) x y) (d.flat_coordinates hχ hp hx),he]

theorem volume_frame (o : d.Oriented) (hp : p ∈ d.domain) (u v : TangentSpace S p.2)
    (hu : d.ambient.h p.1 p.2 u u = 1) (hv : d.ambient.h p.1 p.2 v v = 1)
    (huv : d.ambient.h p.1 p.2 u v = 0)
    (hVu : d.ambient.h p.1 p.2 (d.V p).2 u = 0)
    (hVv : d.ambient.h p.1 p.2 (d.V p).2 v = 0) :
    |d.volume o p hp ![d.T p,d.V p,(0,u),(0,v)]| = 1 := by
  letI := tangent_finite S p.2
  have hd : finrank ℝ (ℝ × TangentSpace S p.2) = 4 := by
    rw [finrank_prod,tangent_finrank,← finrank_prod]
    exact d.interior.dimension_four
  have hs := d.screen_valid hp
  have ht (w : TangentSpace S p.2) : d.flat p hp (d.T p) (0,w) = 0 := by
    rw [d.T_pair hp,mul_zero]
  have hn (w : TangentSpace S p.2) :
      d.flat p hp (d.V p) (0,w) = d.ambient.h p.1 p.2 (d.V p).2 w := by
    rw [flat_apply,mul_zero,zero_add]
  have h (x y : TangentSpace S p.2) : d.flat p hp (0,x) (0,y) = d.ambient.h p.1 p.2 x y := by
    rw [flat_apply,mul_zero,zero_add]
  have symm (x y : ℝ × TangentSpace S p.2) : d.flat p hp x y = d.flat p hp y x :=
    hs.symm x y
  refine volume_abs _ _ hd ?_
  intro i j
  fin_cases i <;> fin_cases j
  · exact hs.time
  · exact hs.orthogonal
  · exact ht u
  · exact ht v
  · exact hs.orthogonal'
  · exact hs.unit
  · exact (hn u).trans hVu
  · exact (hn v).trans hVv
  · exact (symm _ _).trans (ht u)
  · exact (symm _ _).trans ((hn u).trans hVu)
  · exact (h u u).trans hu
  · exact (h u v).trans huv
  · exact (symm _ _).trans (ht v)
  · exact (symm _ _).trans ((hn v).trans hVv)
  · exact (symm _ _).trans ((h u v).trans huv)
  · exact (h v v).trans hv

end Curvature.Optical.ClosedData
