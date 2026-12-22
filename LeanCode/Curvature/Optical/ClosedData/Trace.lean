import Curvature.Optical.ClosedData.Torsion
import Curvature.Geometry.OpticalCurvature.Trace

/-!
# Closed screen traces

For `st:x3-098:closed-optical-data`, trace each projected second
form against the screen metric. In a product chart this is the
ordinary ambient endomorphism trace, since the two normal entries vanish.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas Coarea
open Chart (Form Lin)

private theorem projected_trace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {s : Screen V} (h : s.Valid) (F : Tensor V 0 2)
    (ht : bilinear F s.T s.T = 0) (hn : bilinear F s.N s.N = 0) :
    s.trace F = LinearMap.trace ℝ V (s.flat.symm.toLinearMap.comp (bilinear F)) := by
  obtain ⟨e,he⟩ := h.ortho
  rw [h.signed_trace he,h.trace_sum he]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    ht,hn,neg_zero,zero_add]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => ℝ × E
local notation "W" => cylinder a c E

def tau (p : ℝ × M) (hp : p ∈ d.domain) : ℝ :=
  letI := tangent_finite S p.2
  (d.screen p hp).trace (d.chi p hp)

def tauBar (p : ℝ × M) (hp : p ∈ d.domain) : ℝ :=
  letI := tangent_finite S p.2
  (d.screen p hp).trace (d.chiBar p hp)

theorem second_trace (f : Vector d) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    letI := tangent_finite S p.2
    (d.screen p hp).trace (d.second f p hp) =
      Chart.traceL ((d.metricIn χ (coords χ p)).inverse.comp
        (d.secondIn χ (f.rep χ) (coords χ p))) := by
  letI := tangent_finite S p.2
  let s := d.screen p hp
  have hs := d.screen_valid hp
  have ht : bilinear (d.second f p hp) s.T s.T = 0 := by
    rw [d.second_apply,hs.proj_T,map_zero]
  have hv : bilinear (d.second f p hp) s.N s.N = 0 := by
    rw [d.second_apply,hs.proj_N,map_zero]
  let L := linear hχ hx
  let A := s.flat.symm.toLinearMap.comp (bilinear (d.second f p hp))
  let B := (d.metricIn χ (coords χ p)).inverse.comp (d.secondIn χ (f.rep χ) (coords χ p))
  have hi := d.metricIn_invertible hχ hp.1 hx
  have he (v : Tangent E p) : L (A v) = B (L v) := by
    apply hi.injective
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := L.surjective w
    have H := d.flat_coordinates hχ hp hx (A v) u
    change d.flat p hp (A v) u = d.metricIn χ (coords χ p) (L (A v)) (L u) at H
    rw [← H,show d.flat p hp (A v) = bilinear (d.second f p hp) v from
      LinearEquiv.apply_symm_apply _ _,show B (L v) = _ from rfl,ContinuousLinearMap.comp_apply,hi.self_apply_inverse]
    exact d.second_coordinates f hχ hp hx v u
  have hc : L.conj A = B.toLinearMap := by
    apply LinearMap.ext
    intro w
    rw [LinearEquiv.conj_apply_apply,he,L.apply_symm_apply]
    rfl
  rw [projected_trace hs _ ht hv,Chart.traceL_apply,← hc]
  exact (LinearMap.trace_conj' A L).symm

theorem tau_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : d.tau p hp = d.tauIn χ (coords χ p) :=
  d.second_trace d.outgoing hχ hp hx

theorem tauBar_coordinates (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : d.tauBar p hp = d.tauBarIn χ (coords χ p) :=
  d.second_trace d.incoming hχ hp hx

theorem traceIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) {Y : D → Form D} (hY : ExtendsAt ∞ W (coords χ p) Y) :
    ExtendsAt ∞ W (coords χ p) (fun z => Chart.traceL ((d.metricIn χ z).inverse.comp (Y z))) := by
  letI := FiniteDimensional.complete ℝ E
  have hz : coords χ p ∈ W := mem hp.1.1
  have hi := (d.metricIn_ext hχ hp.1 hx).inverse hz (d.metricIn_invertible hχ hp.1 hx)
  exact (hi.clm_comp hY hz).smooth_comp hz (Chart.traceL (E := D)).contDiff

theorem tauIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : ExtendsAt ∞ W (coords χ p) (d.tauIn χ) :=
  d.traceIn_ext hχ hp hx (d.chiIn_ext hχ hp hx)

theorem tauBarIn_ext (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : ExtendsAt ∞ W (coords χ p) (d.tauBarIn χ) :=
  d.traceIn_ext hχ hp hx (d.chiBarIn_ext hχ hp hx)

end Curvature.Optical.ClosedData
