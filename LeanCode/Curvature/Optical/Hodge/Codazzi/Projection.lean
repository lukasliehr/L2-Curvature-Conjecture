import Curvature.Optical.Hodge.Codazzi.Basic
import Curvature.Optical.SectionCurl.Commutator.Rotation.Metric

/-!
# Projection onto a transported section

For `st:hodge:codazzi`, the section Christoffel symbols are the
projected ambient derivatives of the spatial columns. Both derivatives
obey the metric product rule and have zero torsion. This argument also
applies at either cap, since the spatial directions do not leave it.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Transported.Along (cov)
open SectionCurl.Commutator (Γ D Z D_eval₂)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "C" => ClosedData.cylinder 0 s X
local notation "S" => 𝓘(ℝ,E)
local notation "J₀" => Time.Domain.closedInterval G.d.lt

def nablaZ (ξ : OpenPartialHomeomorph M E) (z : ℝ × X) (a b : X) :=
  cov C (G.P.ΦIn ξ) (G.d.Γ ξ) (0,a) (fun y => G.P.ZIn ξ y b) z

def error (ξ : OpenPartialHomeomorph M E) (z : ℝ × X) (a b c : X) :=
  G.d.metricIn ξ (G.P.ΦIn ξ z) (G.nablaZ ξ z a b) (G.P.ZIn ξ z c) -
    G.γ z (Γ G.γ z a b) c

theorem error_symm (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C) (hx : G.x z ∈ ξ.source)
    (a b c : X) : G.error ξ z a b c = G.error ξ z b a c := by
  have he : G.nablaZ ξ z a b = G.nablaZ ξ z b a :=
    (G.P.along hξ (G.on_face hz) hx).torsion (0,a) (0,b)
  rw [error,error,he,G.P.commutator_metric.Γ_symm hz]

theorem error_skew (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C) (hx : G.x z ∈ ξ.source)
    (a b c : X) : G.error ξ z a b c = -G.error ξ z a c b := by
  have h := G.P.along hξ (G.on_face hz) hx
  have he : (fun y => G.γ y b c) =ᶠ[𝓝[C] z]
      fun y => G.d.metricIn ξ (G.P.ΦIn ξ y) (G.P.ZIn ξ y b) (G.P.ZIn ξ y c) := by
    filter_upwards [G.P.near (G.on_face hz) hx] with y hy
    exact (G.P.metric_pair hξ hy.1 hy.2 b c).symm
  have hm : D J₀ (SectionCurl.Commutator.Z a) (fun y => G.γ y b c) z =
      G.γ z (Γ G.γ z a b) c + G.γ z b (Γ G.γ z a c) := by
    rw [D_eval₂ (SectionCurl.Commutator.Z a) hz G.P.commutator_metric.smooth]
    exact G.P.commutator_metric.compatible_space hz a b c
  have hp : fderivWithin ℝ (fun y =>
      G.d.metricIn ξ (G.P.ΦIn ξ y) (G.P.ZIn ξ y b) (G.P.ZIn ξ y c)) C z (0,a) =
      G.d.metricIn ξ (G.P.ΦIn ξ z) (G.nablaZ ξ z a b) (G.P.ZIn ξ z c) +
      G.d.metricIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z b) (G.nablaZ ξ z a c) :=
    h.pairing (0,a) (h.tangent_diff (0,b)) (h.tangent_diff (0,c))
  have hs : fderivWithin ℝ (fun y => G.γ y b c) C z (0,a) = _ := hm
  rw [he.fderivWithin_eq (he.eq_of_nhdsWithin hz),hp,h.symm (G.P.ZIn ξ z b),
    G.P.γ_symm (G.on_face hz) b] at hs
  unfold error
  linarith only [hs]

theorem error_zero (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C) (hx : G.x z ∈ ξ.source)
    (a b c : X) : G.error ξ z a b c = 0 := by
  have h := G.error_symm hξ hz hx
  have k := G.error_skew hξ hz hx
  linarith only [h a b c,k b a c,h b c a,k c b a,h c a b,k a c b]

theorem projected_nablaZ (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C) (hx : G.x z ∈ ξ.source)
    (a b : X) :
    G.d.projIn ξ (G.P.ΦIn ξ z) (G.nablaZ ξ z a b) =
      G.P.ZIn ξ z (Γ G.γ z a b) :=
  G.P.project_eq hξ (G.on_face hz) hx _ _ fun c =>
    sub_eq_zero.mp (G.error_zero hξ hz hx a b c)

end Curvature.Optical.Hodge.Geometry
