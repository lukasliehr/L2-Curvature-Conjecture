import Curvature.Optical.Bootstrap.Mass.Time
import Curvature.Optical.ClosedData.Extensions

/-!
# Smoothness of the classical mass through the caps

For `st:fd112-2:mass` take the incoming derivative on the ambient
closed cylinder before restricting to the chosen face. Smooth local
extensions determine this whole derivative at each cap. The spatial
chart used by the definition of the mass is the identity.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff)
open Heat (Profiles)
open Angular (Space)
open ClosedData

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "S" => 𝓘(ℝ,Space)
local notation "ξ" => OpenPartialHomeomorph.refl Space
local notation "W" => ClosedData.cylinder 0 s Space

private theorem ambient_nu (d : ClosedData 0 s Space Space)
    {x : ℝ × Space} (hx : x ∈ d.domain) : d.nu x = d.nuIn ξ x := by
  have he : ξ ∈ maximalAtlas S ∞ Space := chart_mem_maximalAtlas (0:Space)
  have hy : x.2 ∈ (ξ).source := mem_univ _
  rw [ClosedData.nu,Pi.add_apply,ClosedData.delta,d.k_coordinates he hx.1 hy,ClosedData.q,
    d.spatial_scalar he hx hy (f := fun r => Real.log (d.ambient.n r)) (d.log_n_ext he hx hy)
      (fun _ _ h => congrArg Real.log (d.lapseIn_eq h)),
    Atlas.differential_apply,← d.VIn_eq he hx hy]
  rfl

private theorem ambient_B (d : ClosedData 0 s Space Space)
    {x : ℝ × Space} (hx : x ∈ d.domain) : d.B x = d.BIn ξ x := by
  have he : ξ ∈ maximalAtlas S ∞ Space := chart_mem_maximalAtlas (0:Space)
  have hy : x.2 ∈ (ξ).source := mem_univ _
  have hb := d.linear_B he hx hy
  change ((d.B x).1,mfderiv S S id x.2 (d.B x).2) = d.BIn ξ x at hb
  rw [mfderiv_id] at hb
  exact hb

theorem mass_smooth : ContDiffOn ℝ ∞ A.mass (Planar.strip s) := by
  let G := A.setting
  have he : ξ ∈ maximalAtlas S ∞ Space := chart_mem_maximalAtlas (0:Space)
  have hn : ContDiffOn ℝ ∞ (fun z => G.d.nu (G.Φ z)) (Planar.strip s) := by
    intro z hz
    exact (G.restrict_ext he hz (mem_univ _) (G.d.nuIn_ext he (G.mem hz) (mem_univ _))
      (fun _ hy _ => ambient_nu G.d (G.mem hy))).regular hz
  have hb : ContDiffOn ℝ ∞
      (fun z => fderivWithin ℝ (G.d.tauIn ξ) W (G.Φ z) (G.d.B (G.Φ z)))
      (Planar.strip s) := by
    intro z hz
    have ht := (G.d.tauIn_ext he (G.mem hz) (mem_univ _)).derivative (unique G.d.lt)
    have hB := G.d.BIn_ext he (G.mem hz) (mem_univ _)
    refine (G.restrict_ext he hz (mem_univ _) (ht.clm_apply hB (G.P.maps ξ hz)) ?_).regular hz
    intro y hy _
    exact congrArg (fderivWithin ℝ (G.d.tauIn ξ) W (G.Φ y)) (ambient_B G.d (G.mem hy))
  exact hb.sub (hn.mul G.τ_smooth)

end Curvature.Optical.Bootstrap.Joint
