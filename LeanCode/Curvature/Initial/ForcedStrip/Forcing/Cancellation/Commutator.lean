import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Bridge
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Derivative

/-!
# The scalar commutator on the forced strip

For `st:initial-angular:r-forcing`, identify the intrinsic Laplacian
on every open level through the point. The normal derivative at an
interior point depends only on the common open germ.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {f l : Ambient → ℝ} (H : Datum τ CL ε g k F) (d : Direction w)
    (hx : x ∈ F.inside w)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Δ" => F.laplaceP g w
local notation "Dₙ" => F.nScalar g w
local notation "E" => F.laplaceP g w (F.a g w)
local notation "L" => (fun y => (F.a g w y)⁻¹)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "M" => Local.ambient g
local notation "φ" => (fun y => F.u (y,w))
local notation "S" => F.inside w
local notation "O" => F.S w

open Bridge
include H hx

theorem laplace_differentiable (hf : ContDiffOn ℝ ∞ f S) :
    DifferentiableWithinAt ℝ (Δ f) O x := by
  let G := H.open_extension (F.open_inside w) Subset.rfl
  have he : Δ f =ᶠ[𝓝 x] G.data.levelLaplace f := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy
    exact (laplace_eq hy G hf.contMDiffOn (l := f) (fun _ _ => rfl) H).symm
  have hh := mdifferentiableAt_iff_differentiableAt.mp
    (G.data.laplace_diff hx hf.contMDiffOn)
  exact (hh.congr_of_eventuallyEq he).differentiableWithinAt

theorem divP_dP (hf : ContDiffOn ℝ ∞ f S) : F.divP g w (F.dP g w f) x = Δ f x :=
  divergence_gradient H hx (H.open_extension (F.open_inside w) Subset.rfl)
    hf.contMDiffOn (fun _ _ => rfl)

theorem normal_commutator (hf : ContDiffOn ℝ ∞ f S) :
    a x ^ 2 * (Dₙ (fun y => (a y)⁻¹ * Δ f y) x - (a x)⁻¹ * Δ (Dₙ f) x) =
      -(q x + a x * F.H g w x) * Δ f x + F.divP g w (flux F g w f) x +
      2 * form (g x) (p x) (F.dP g w (Dₙ f) x) + E x * Dₙ f x := by
  let G := H.open_extension (F.open_inside w) Subset.rfl
  have hs : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f S := hf.contMDiffOn
  have hr : EqOn f f S := fun _ _ => rfl
  have hl : EqOn (G.data.levelLaplace f) (Δ f) S :=
    fun _ hy => laplace_eq hy G hs hr H
  have ha : EqOn (LocalLevels.lapse M φ) a S := fun _ hy => G.lapse_eq hy hy.1
  have hw : EqOn (fun y => (LocalLevels.lapse M φ y)⁻¹ * G.data.levelLaplace f y)
      (fun y => (a y)⁻¹ * Δ f y) S := by
    intro y hy
    simp only [ha hy,hl hy]
  have hn : EqOn (LocalLevels.normalAction M φ f) (Dₙ f) S :=
    fun _ hy => action_eq hy G hr
  have hN : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (LocalLevels.normalAction M φ f) S :=
    Optical.smooth_action G.data.metric.toSmoothMetric G.data.open_set G.data.smooth_normal hs
  have he := G.data.normal_laplace hx hs
  rw [G.data.transport_laplace hx hs,action_eq hx G hw,laplace_eq hx G hN hn H,
    adjusted_flux H hx G hs hr,LocalLevels.Data.c,G.mean_eq hx hx.1,G.q_eq hx hx.1,
    ha hx,hl hx,laplace_eq hx G G.data.smooth_lapse ha H,hn hx,
    G.dP_eq hx hx.1 G.data.smooth_lapse (b := a) (fun _ hy => ha hy.1),
    G.dP_eq hx hx.1 hN (b := Dₙ f) (fun _ hy => hn hy.1)] at he
  rw [he]
  change -q x * Δ f x + (_ - _) + 2 * form (g x) (p x) (F.dP g w (Dₙ f) x) + _ = _
  ring

theorem N_E :
    Dₙ E x = F.divP g w (F.dP g w q) x + (a x)⁻¹ * F.divP g w (flux F g w a) x -
      F.H g w x * E x + 2 * (a x)⁻¹ * form (g x) (p x) (F.dP g w q x) +
      (a x)⁻¹ * q x * E x := by
  have ha := ((H.inverse.joint_a H.ambient).restrict w).smooth
  have hq := ((H.inverse.joint_q H.ambient).restrict w).smooth
  have hu : S ⊆ O := fun _ hy => hy.1
  have hh := normal_commutator H hx (ha.mono hu)
  have hp := H.inverse.a_pos H.ambient.data.positive w hx.1
  have hi : DifferentiableWithinAt ℝ L O x :=
    (ha.differentiableOn (by simp) _ hx.1).inv hp.ne'
  rw [N_mul H hx hi (laplace_differentiable H hx (ha.mono hu)),N_inv H hx] at hh
  rw [divP_dP H hx (hq.mono hu)]
  change a x ^ 2 * (-((a x)⁻¹)^2 * q x * E x + (a x)⁻¹ * Dₙ E x - (a x)⁻¹ * Δ q x) =
      -(q x + a x * F.H g w x) * E x + F.divP g w (flux F g w a) x +
      2 * form (g x) (p x) (F.dP g w q x) + E x * q x at hh
  field_simp at hh ⊢
  linarith only [hh]

end Curvature.Initial.ForcedStrip.Forcing
