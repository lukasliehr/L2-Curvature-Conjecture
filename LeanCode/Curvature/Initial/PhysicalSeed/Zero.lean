import Curvature.Initial.PhysicalSeed.Choice
import Curvature.Initial.PhysicalSeed.Flat

/-!
# The affine seed from the same graph family at size zero
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalSeed
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open Optical (Dx Dxx phaseMap PhaseSpace)
open Optical.NormalData (ChartBounds signed signs plus minus column column_apply column_norm)
open RicciCoordinates (form field)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {g h : Field} {u : Seed} {K : ℝ} {w : Sphere} {x : Space}

open Annulus (CutoffInput Parameters)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U)
open Inversion (flat)
variable {a : Extension.Classical.Choices} {A : Extension.Classical.Setup a} {p₀ : Parameters A}
    {a₀ : CutoffData.Choices p₀} {φ : CutoffData.Spatial}

namespace Choice
variable (W : Choice a₀ φ) (D : CutoffInput p₀) (hs : D.d.η.toReal ≤ W.εS)
    (B : Frame) (hz : D.d.η.toReal = 0)
local notation "F" => W.graph D hs B

include hz

theorem affine_height (w : Sphere) {z : Parabolic.Graph.Label} (ht : z ∈ Continuity.box 2) :
    (F).f w z = z.1 := by
  let V := (W.family D hs).member (B.Q w) (B.orthogonal w)
  exact (V.zero hz).2 z.1 ⟨ht.1.1,(WithTop.coe_le_coe.mpr ht.1.2).trans_lt V.later⟩ z.2

theorem flat_value : W.seed D hs B = flat := by
  funext z
  obtain ⟨x,w⟩ := z
  by_cases hx : x ∈ (F).inside w
  · have he : CutoffData.R F (x,w) = 0 := by
      obtain ⟨v,hv,rfl⟩ := hx.1
      change (F).u ((F).X w v,w) - ⟪(F).X w v,w.val⟫ = 0
      rw [(F).u_X w hv,(F).height_X,affine_height W D hs B hz w hv,sub_self]
    rw [seed,CutoffData.U_inside _ _ hx,he,mul_zero,add_zero]
    rfl
  exact CutoffData.U_outside φ F hx

theorem flat_seed : D.h = (fun _ => 1) ∧ D.g = (fun _ => 1) ∧ D.k = (fun _ => 0) ∧
    W.seed D hs B = flat ∧ Optical.PreparedInitial.M₀ (W.seed D hs B) = 0 := by
  obtain ⟨hh,hg,hk⟩ := zero_data (W.strip.normalized D) hz
  have he := flat_value W D hs B hz
  exact ⟨hh,hg,hk,he,he.symm ▸ flat_hessian⟩

end Choice

end Curvature.Initial.PhysicalSeed
