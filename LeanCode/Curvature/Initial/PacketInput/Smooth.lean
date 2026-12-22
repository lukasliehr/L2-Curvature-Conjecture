import Curvature.Initial.PacketInput.Profile
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smoothness of the packet state at each sign

Pass through the inverse metric, the spatial differential of the
signed phase and the positive scalar speed. No regularity of the
choice of angular frames or graph coordinates enters this argument.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketInput
open Angular (Sphere Space planeAt)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field Plane)
open Bounds (GraphData Profile State)
open ScalarAssembly (Phase Comparison)
open DiagonalCaps (Geometry)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Matrix
open Parabolic.Graph.Coefficient (project project_eq)
open Inversion (G q c)

local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

namespace Input
variable {P : Parameters} {ε : ℝ} (D : Input P ε) (σ : Sign)

theorem speed_smooth :
    ContMDiff A 𝓘(ℝ,ℝ) ∞ (fun z : Space × Sphere => D.prepared.a σ z.2 z.1) := by
  have he (z : Space × Sphere) : D.prepared.a σ z.2 z.1 = (c D.g D.u σ z)⁻¹ := by
    rcases z with ⟨x,w⟩
    rw [D.prepared.c_eq,inv_inv]
  rw [funext he]
  exact (Inversion.c_smooth D.prepared.data D.graph.metric σ).inv₀
    (fun z => (Inversion.c_pos D.prepared.data D.graph.metric σ z).ne')

theorem grad_smooth :
    ContMDiff A 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => D.prepared.grad σ z.2 z.1) := by
  have hg : ContDiff ℝ ∞ (RicciCoordinates.field (G D.g)) :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular D.graph.metric.inverse.smooth.contDiffOn)
  let L := (InnerProductSpace.toDual ℝ Space).symm
  have he (z : Space × Sphere) : D.prepared.grad σ z.2 z.1 =
      L (RicciCoordinates.field (G D.g) z.1 (q D.u σ z)) := by
    rcases z with ⟨x,w⟩
    apply ext_inner_right ℝ
    intro v
    rw [D.prepared.grad_eq]
    change _ = ⟪(InnerProductSpace.toDual ℝ Space).symm
      (RicciCoordinates.form (G D.g x) (q D.u σ (x,w))),v⟫
    rw [InnerProductSpace.toDual_symm_apply,RicciCoordinates.form_symm
      (isHermitian_iff_isSymm.mp (D.graph.metric.inverse.positive x).isHermitian),
      Parabolic.Graph.form_inner,real_inner_comm]
  rw [funext he]
  exact L.contDiff.contMDiff.comp ((hg.contMDiff.comp contMDiff_fst).clm_apply
    (Inversion.q_smooth D.prepared.data σ))

theorem normal_smooth :
    ContMDiff A 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => D.prepared.N σ z.2 z.1) :=
  (D.speed_smooth σ).smul (D.grad_smooth σ)

theorem state_smooth : ContMDiff A 𝓘(ℝ,State) ∞ (D.prepared.state σ) := by
  let g (x : Space) := Einstein.symmetric (D.g x)
    (isHermitian_iff_isSymm.mp (D.graph.metric.positive x).isHermitian)
  have hg : ContDiff ℝ ∞ g := by
    have he : g = (project 3) ∘ D.g :=
      funext fun x => Subtype.ext (project_eq
        (isHermitian_iff_isSymm.mp (D.graph.metric.positive x).isHermitian)).symm
    rw [he]
    exact (project 3).contDiff.comp D.graph.metric.smooth
  have hw : ContMDiff A 𝓘(ℝ,Space) ∞ (fun z : Space × Sphere => z.2.val) :=
    (contMDiff_coe_sphere (n := 2)).comp contMDiff_snd
  exact State.coords.symm.contDiff.contMDiff.comp
    ((hw.prodMk_space (hg.contMDiff.comp contMDiff_fst)).prodMk_space
      ((D.speed_smooth σ).prodMk_space (D.normal_smooth σ)))

end Input

end Curvature.Initial.PacketInput
