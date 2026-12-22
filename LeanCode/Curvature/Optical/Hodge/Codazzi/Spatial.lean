import Curvature.Optical.Hodge.Codazzi.Projection
import Curvature.Optical.Acceleration.Bridge

/-!
# Restricting the derivative of the null second form

For `st:hodge:codazzi`, differentiate its scalar evaluation on two
parameter columns. The two differentiated columns combine with
the section Christoffel corrections to give the ambient covariant
derivative on the lifted directions.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open SectionCurl.Commutator (Γ D Z D_eval₂)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "C" => ClosedData.cylinder 0 s X
local notation "W" => ClosedData.cylinder 0 s E
local notation "S" => 𝓘(ℝ,E)
local notation "J₀" => Time.Domain.closedInterval G.d.lt

theorem second_smooth : ContDiffOn ℝ ∞ G.P.second C :=
  fun _ hz => (G.P.smooth_second (G.on_face hz)).regular hz

theorem spatial_second (hz : z ∈ C) (a b c : X) :
    bilinear (G.spatial G.χ hz.1 z.2 a) b c =
      D J₀ (SectionCurl.Commutator.Z a) (fun y => G.P.second y b c) z -
        (G.P.second z (Γ G.γ z a b) c + G.P.second z b (Γ G.γ z a c)) := by
  have he := SectionCurl.Commutator.spatial_tensor (J := J₀) (γ := G.γ)
    G.second_smooth hz (G.γ_metric hz.1) a
  rw [D_eval₂ (SectionCurl.Commutator.Z a) hz G.second_smooth]
  exact (congrArg (fun F => bilinear F b c) he).trans (bilinear_ofBilinear _ b c)

private theorem projected_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Chart.Form V) (P : V →L[ℝ] V)
    (hP : ∀ u v, H (P u) (P v) = H u v) (r : ℝ) (u v u' v' X Y : V)
    (hu : P u = u) (hv : P v = v) :
    H u v' + (H u' v + r) - (H (P (u' + X)) v + H u (P (v' + Y))) =
      r - (H X v + H u Y) := by
  have ha := hP (u' + X) v
  have hb := hP u (v' + Y)
  rw [hv,map_add H,add_apply] at ha
  rw [hu,map_add (H u) v' Y] at hb
  linarith only [ha,hb]

theorem spatial_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C)
    (hx : G.x z ∈ ξ.source) (a b c : X) :
    bilinear (G.spatial G.χ hz.1 z.2 a) b c =
      G.d.gradTwoIn ξ (G.d.chiIn ξ) (G.P.ΦIn ξ z)
        (G.P.ZIn ξ z a) (G.P.ZIn ξ z b) (G.P.ZIn ξ z c) := by
  have hΦ := (G.P.along hξ (G.on_face hz) hx).df
  have hs := G.P.smooth_ZIn hξ (G.on_face hz) hx
  have hd (u) := ((hs.regular hz).clm_apply (contDiffWithinAt_const (c := u))).differentiableWithinAt
    (by simp)
  have he : (fun y => G.P.second y b c) =ᶠ[𝓝[C] z]
      fun y => (G.d.chiIn ξ ∘ G.P.ΦIn ξ) y (G.P.ZIn ξ y b) (G.P.ZIn ξ y c) := by
    filter_upwards [G.P.near (G.on_face hz) hx] with y hy
    exact (G.P.χ_apply _ _ _).symm.trans (G.chi_chart hξ hy.1.1 hy.2 b c)
  have hF := ((G.d.chiIn_ext hξ (G.mem hz) hx).regular (G.P.maps ξ hz)).differentiableWithinAt
    (by simp)
  have hc := hF.comp z hΦ (G.P.maps ξ)
  have h₀ (v w) : G.P.second z v w =
      G.d.chiIn ξ (G.P.ΦIn ξ z) (G.P.ZIn ξ z v) (G.P.ZIn ξ z w) :=
    (G.P.χ_apply _ _ _).symm.trans (G.chi_chart hξ hz hx v w)
  rw [G.spatial_second hz,h₀,h₀,← G.projected_nablaZ hξ hz hx,← G.projected_nablaZ hξ hz hx]
  unfold D
  change fderivWithin ℝ (fun y => G.P.second y b c) C z (0,a) - _ = _
  rw [he.fderivWithin_eq (he.eq_of_nhdsWithin hz),fderivWithin_clm_apply
    (ClosedData.unique G.d.lt z hz) (hc.clm_apply (hd b)) (hd c),
    fderivWithin_clm_apply (ClosedData.unique G.d.lt z hz) hc (hd b),
    fderivWithin_comp z hF hΦ (G.P.maps ξ) (ClosedData.unique G.d.lt z hz)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply]
  have hp (u v) : G.d.chiIn ξ (G.P.ΦIn ξ z) (G.d.projIn ξ (G.P.ΦIn ξ z) u)
      (G.d.projIn ξ (G.P.ΦIn ξ z) v) = G.d.chiIn ξ (G.P.ΦIn ξ z) u v := by
    simp only [G.d.chiIn_apply,Transported.ΦIn,G.d.projIn_eq hξ (G.mem hz) hx,
      (G.d.screenIn_valid hξ (G.mem hz) hx).proj_proj]
  unfold gradTwoIn nablaZ Transported.Along.cov
  exact projected_pair _ _ hp _ _ _ _ _ _ _ (G.proj_Z hξ hz hx b) (G.proj_Z hξ hz hx c)

end Curvature.Optical.Hodge.Geometry
