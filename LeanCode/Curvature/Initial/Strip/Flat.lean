import Curvature.Initial.Strip.Flat.Incoming
import Curvature.Initial.Strip.Flat.Quantities

/-!
# All five norm sums vanish on the affine solution

For `st:PI-regx:forced-strip:theorem`, the identity height solves
the equation up to infinite time. The same representatives give
the asserted norms on each finite strip, with exact zero bounds.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Strip.Flat
open Parabolic.Graph (Field Label)
open Continuity (low high bulk leafSup)
open SpatialBounds (firstSum secondSum thirdSum NormBounds)
open Local (rotate)
open RicciCoordinates (Mat)

local notation "time" => (Prod.fst : Label → ℝ)
local notation "unit" => (fun _ : Label => (1:ℝ))

variable (b c : ℝ)

private theorem bulk_vanish {T : Label → ℝ} (p : ℝ≥0∞) (he : ∀ w, T w = 0) :
    bulk b I time p T = 0 := by
  rw [bulk,show T ∘ Parabolic.Graph.labels (Continuity.times b) time = 0 from
    funext fun _ => he _,eLpNorm_zero]

private theorem leaf_vanish {T : Label → ℝ} (p : ℝ≥0∞) (he : ∀ w, T w = 0) :
    leafSup b I time p T = 0 :=
  Continuity.leafSup_zero _ (fun w _ => he w)

theorem low_zero : low b c I time unit = 0 := by
  have he (w) : Continuity.a I time unit w - 1 = 0 := sub_eq_zero.mpr (lapse_one w)
  rw [low,leaf_vanish b _ he,leaf_vanish b _ (grad_length_zero c),bulk_vanish b _ he,
    bulk_vanish b _ (tangent_length_zero c),bulk_vanish b _ gauss_zero]
  simp

theorem high_zero : high b c I time unit = 0 :=
  bulk_vanish b _ (theta_length_zero c)

theorem first_zero : firstSum b c I time unit = 0 := by
  have he (w) : Continuity.a I time unit w - 1 = 0 := sub_eq_zero.mpr (lapse_one w)
  rw [firstSum,bulk_vanish b _ he,leaf_vanish b _ (grad_length_zero c),
    bulk_vanish b _ (tangent_length_zero c),bulk_vanish b _ (theta_length_zero c),
    leaf_vanish b _ (theta_size_zero c)]
  simp

theorem second_sum_zero : secondSum b c I time unit = 0 := by
  rw [secondSum,leaf_vanish b _ (theta_size_zero c),leaf_vanish b _ (v_length_zero c),
    bulk_vanish b _ (Na_zero c),bulk_vanish b _ (theta_size_zero c),bulk_vanish b _ (v_length_zero c)]
  simp

theorem third_zero : thirdSum b c I time unit = 0 := by
  have he (w) : Continuity.a I time unit w - 1 = 0 := sub_eq_zero.mpr (lapse_one w)
  rw [thirdSum,bulk_vanish b _ (Nv_length_zero c),bulk_vanish b _ (Dq_length_zero c),
    leaf_vanish b _ he]
  simp

theorem norms {Q : Mat 3} (hQ : Qᵀ * Q = 1) (b c D₀ CL : ℝ) :
    NormBounds b c (rotate Q I) (incoming hQ).solution.f (incoming hQ).solution.dt 0 D₀ CL := by
  rw [height hQ,dt hQ,rotate_I hQ]
  exact ⟨(low_zero b c).trans_le bot_le,(high_zero b c).trans_le bot_le,
    (first_zero b c).trans_le bot_le,(second_sum_zero b c).trans_le bot_le,
    (third_zero b c).trans_le bot_le⟩

end Curvature.Initial.Strip.Flat
