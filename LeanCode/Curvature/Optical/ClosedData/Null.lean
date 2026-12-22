import Curvature.Optical.ClosedData.Extensions

/-!
# The closed eikonal equality on covectors

Definition `st:x3-098:closed-optical-data`. With U decreasing in time,
raising dU gives the outgoing generator divided by the positive optical
normalization. In particular its Lorentzian squared norm vanishes on
the entire relative optical domain.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.ClosedData
open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)

theorem LIn_pair (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source)
    (u : ℝ × E) :
    d.metricIn χ (coords χ p) (d.LIn χ (coords χ p)) u =
      d.b p * d.dUIn χ (coords χ p) u := by
  let z := coords χ p
  have he : d.LIn χ z = d.TIn χ z + (0,d.VIn χ z) := by simp [LIn,TIn]
  have hn : 0 < d.ambient.n p := d.positive p.1 hp.1.1 p.2
  have ht := d.TUIn_eq hχ hp hx
  rw [TUIn,d.lapseIn_eq hx] at ht
  have hd : d.dUIn χ z (1,0) = d.ambient.n p * d.TU p := by
    rw [← ht,mul_inv_cancel_left₀ hn.ne']
  have h₁ : d.dUIn χ z u = u.1 * (d.ambient.n p * d.TU p) + d.dUIn χ z (0,u.2) := by
    nth_rw 1 [NormalFoliation.split u]
    rw [map_add,map_smul,smul_eq_mul,← hd]
    rfl
  rw [he,map_add (d.metricIn χ z),add_apply,d.TIn_pair hx hp.1,d.VIn_pair hχ hp hx u,h₁,mul_add]
  congr 1
  have ht' := (d.negative hp).ne
  rw [b]
  field_simp

theorem gradientIn_ambient (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) :
    (d.metricIn χ (coords χ p)).inverse (d.dUIn χ (coords χ p)) =
      (d.b p)⁻¹ • d.LIn χ (coords χ p) := by
  have hi := d.metricIn_invertible hχ hp.1 hx
  apply hi.injective
  rw [hi.self_apply_inverse,map_smul]
  apply ContinuousLinearMap.ext
  intro u
  rw [smul_apply,smul_eq_mul,d.LIn_pair hχ hp hx,inv_mul_cancel_left₀ (d.b_pos hp).ne']

theorem null (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    let z := coords χ p
    d.dUIn χ z ((d.metricIn χ z).inverse (d.dUIn χ z)) = 0 := by
  intro z
  let s := d.screenIn hχ hp hx
  have hs := d.screenIn_valid hχ hp hx
  have hL : d.LIn χ z = s.T + s.N := by
    change d.LIn χ z = d.TIn χ z + (0,d.VIn χ z)
    simp [LIn,TIn]
  have hn : d.metricIn χ z (d.LIn χ z) (d.LIn χ z) = 0 := by
    rw [hL]
    change s.flat (s.T + s.N) (s.T + s.N) = 0
    rw [map_add s.flat,LinearMap.add_apply,map_add,map_add,hs.time,hs.orthogonal,
      hs.orthogonal',hs.unit]
    norm_num
  rw [d.LIn_pair hχ hp hx] at hn
  rw [d.gradientIn_ambient hχ hp hx,map_smul,(mul_eq_zero.mp hn).resolve_left (d.b_pos hp).ne',
    smul_zero]

end Curvature.Optical.ClosedData
