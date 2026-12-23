import Curvature.Optical.CutTrace.Setting
import Curvature.Optical.MassiveShear.Fields
import Curvature.Optical.MassiveShear.Prefix.FaceOf

/-!
# The fields of a Hodge setting over the same phase

For Theorem `st:fd115-2:massive`. Let a Hodge setting carry the phase of the geometry. Then its
torsion, the form `κ̄`, the section gradient of the null expansion and the null components of the
curvature are the values of the fields of the phase on the frame of the face. The vectors of the
frame are tangent to the sections, so the projections in the definitions act trivially on them.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix.Carries

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open Sharp (X)
open Tensor (oneFormEquiv)

local notation "ρ₀" => chartAt Space (0 : Space)

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} {z : ℝ × X}
    {H : Hodge.Setting S Space Space} (h : Carries H G v θ)
    (hz : z ∈ ClosedData.cylinder 0 S X)

omit h hz in
private theorem mem_atlas : ρ₀ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space :=
  chart_mem_maximalAtlas (0 : Space)

include h hz

theorem lift_eq (u : X) : H.P.ZIn ρ₀ z u = (0,H.Z z u) := h.face.lift_apply hz u

/-- The lifted vectors are tangent to the sections. -/
theorem proj_lift (u : X) : G.phase.proj (H.Φ z) θ (0,H.Z z u) = (0,H.Z z u) := by
  have h₁ := H.proj_Z mem_atlas hz (mem_univ _) u
  rw [h.lift_eq hz] at h₁
  exact (DFunLike.congr_fun (h.data.projIn_eq (p := H.Φ z) hz.1) _).symm.trans h₁

theorem zeta_value (u : X) : oneFormEquiv X (H.zeta z) u =
    (G.phase.jet (H.Φ z) θ).zeta (0,H.Z z u) := by
  rw [H.zeta_chart mem_atlas hz (mem_univ _),h.lift_eq hz]
  exact DFunLike.congr_fun (h.data.zeta_eq (p := H.Φ z) hz.1) _

theorem kappaBar_value (u : X) : oneFormEquiv X (H.kappaBar z) u =
    (G.phase.jet (H.Φ z) θ).U (0,H.Z z u) := by
  rw [H.kappaBar_chart mem_atlas hz (mem_univ _),h.lift_eq hz]
  exact DFunLike.congr_fun (h.data.kappaBar_eq (p := H.Φ z) hz.1) _

theorem dtau_value (u : X) : oneFormEquiv X (H.w z) u =
    G.phase.gradP θ (fun q => PhaseSlab.tau G.phase q θ) (H.Φ z) (0,H.Z z u) := by
  have h₁ : oneFormEquiv X (H.w z) u = H.d.dPIn ρ₀ (H.d.tauIn ρ₀) (H.Φ z) (H.P.ZIn ρ₀ z u) := by
    refine Eq.trans ?_ (congrArg (fderivWithin ℝ (H.d.tauIn ρ₀) (ClosedData.cylinder 0 S Space)
      (H.Φ z)) (H.proj_Z mem_atlas hz (mem_univ _) u)).symm
    change oneFormEquiv X (BroadFace.Chart.dP H.τ z) u = _
    rw [BroadFace.Chart.dP_apply]
    exact H.scalar_chart mem_atlas hz (mem_univ _)
      (H.d.tauIn_ext mem_atlas (H.mem hz) (mem_univ _))
      (fun _ hy hy' => (H.tau_lift hy).trans (H.d.tau_coordinates mem_atlas (H.mem hy) hy')) u
  rw [h₁,h.lift_eq hz]
  exact DFunLike.congr_fun (h.data.dtau_eq (p := H.Φ z) hz.1) _

theorem curvature_value (x y u w : ℝ × Space) :
    Bel.value (H.curvature z) x y u w = G.slab.four (H.Φ z) x y u w :=
  h.data.curvature_eq (p := H.Φ z) hz.1 x y u w

theorem outgoing_eq : H.outgoing z = G.phase.L (H.Φ z) θ := h.data.LIn_eq (p := H.Φ z) hz.1

theorem incoming_eq : H.incoming z = G.phase.B (H.Φ z) θ := h.data.BIn_eq (p := H.Φ z) hz.1

theorem columns_eq (u : X) : H.columns z u = (0,H.Z z u) := h.lift_eq hz u

theorem alpha_value (u w : X) : bilinear (H.α z) u w =
    G.phase.alpha (H.Φ z) θ (0,H.Z z u) (0,H.Z z w) := by
  rw [H.α_apply hz,h.curvature_value hz,h.outgoing_eq hz,h.columns_eq hz,h.columns_eq hz,
    PositivePhase.alpha_apply,h.proj_lift hz,h.proj_lift hz]

theorem beta_value (u : X) : oneFormEquiv X (H.β z) u =
    G.phase.beta (H.Φ z) θ (0,H.Z z u) := by
  rw [H.β_apply,h.curvature_value hz,h.outgoing_eq hz,h.incoming_eq hz,h.columns_eq hz,
    PositivePhase.beta_apply,h.proj_lift hz]

theorem rho_value : H.ρ z = G.phase.rho (H.Φ z) θ := by
  rw [Hodge.Geometry.ρ,h.curvature_value hz,h.outgoing_eq hz,h.incoming_eq hz]
  rfl

theorem betaBar_value (u : X) : (1/2) * Bel.value (H.curvature z) (H.columns z u) (H.incoming z)
    (H.incoming z) (H.outgoing z) = betaBar G.phase (H.Φ z) θ (0,H.Z z u) := by
  rw [h.curvature_value hz,h.outgoing_eq hz,h.incoming_eq hz,h.columns_eq hz,betaBar_apply,
    h.proj_lift hz]

/-- The dual curvature for the common orientation. -/
theorem sigma_value : CutTrace.sigma H z = G.phase.sigma G.o (H.Φ z) θ := by
  rw [CutTrace.sigma,dif_pos hz]
  exact h.data.sigma_eq (p := H.Φ z) hz.1 (H.mem hz) (h.orientation _ hz.1)

end Curvature.Optical.MassiveShear.Prefix.Carries
