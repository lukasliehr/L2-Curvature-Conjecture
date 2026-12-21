import Curvature.Graph.Heights.Translation.Label
import Curvature.Graph.Heights.Translation.Restricted
import Curvature.Graph.Heights.Extension

/-!
# Lifting the translated height to the partition domain

The original and translated representatives differ by the extension
of a compactly supported C¹ increment. This constructs a class in
the original partition Banach space, with the exact continuous
representative on every label.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData CoreAtlas)
open Labels (Index label working read)
open SmoothMap (rep rep_ae rep_add repLinear)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N}
    {S : Selection p E} {i : Index S} (P : Ball S i)
    {δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) {h x : X}

set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

theorem lifts :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ h, P.small h → ∀ u : D.core.XSpace δ,
      ∃ v : D.core.XSpace δ,
        rep D hd d v = rep D hd d u ∘ P.onLabels (P.move h) ∧
          ‖v-u‖ₑ ≤ C * P.localSize D hd d h u := by
  obtain ⟨C,hC,hb⟩ := P.extend_X D hd d P.compact_η P.support_η
  refine ⟨C,hC,fun h hh u => ?_⟩
  obtain ⟨z,he,hz⟩ := hb (P.increment_smooth hh (P.classical D hd d u))
    (P.local_weak D hd d hh u) (fun _ _ hx => P.increment_off h _ hx)
  refine ⟨u+z,?_,?_⟩
  · rw [rep_add,he,P.onLabels_formula]
  · rw [add_sub_cancel_left]
    exact hz

open scoped Classical in
/-- Extend the local parameter map to all parameters by the identity.
Only the neighbourhood where the derivative perturbation is at most
one half is used in the translated equation. -/
def pull (h : X) (u : D.core.XSpace δ) : D.core.XSpace δ :=
  if hh : P.small h then ((P.lifts D hd d).choose_spec.2 h hh u).choose else u

theorem pull_rep (hh : P.small h) (u : D.core.XSpace δ) :
    rep D hd d (P.pull D hd d h u) = rep D hd d u ∘ P.onLabels (P.move h) := by
  rw [pull,dif_pos hh]
  exact ((P.lifts D hd d).choose_spec.2 h hh u).choose_spec.1

set_option maxHeartbeats 650000 in
theorem pull_error (hh : P.small h) (u : D.core.XSpace δ) :
    ‖P.pull D hd d h u - u‖ₑ ≤ (P.lifts D hd d).choose * P.localSize D hd d h u := by
  have hh' := ((P.lifts D hd d).choose_spec.2 h hh u).choose_spec.2
  rw [pull,dif_pos hh]
  exact hh'

theorem pull_sub (hh : P.small h) (u v : D.core.XSpace δ) :
    P.pull D hd d h (u-v) = P.pull D hd d h u - P.pull D hd d h v := by
  apply rep_injective D hd d
  rw [P.pull_rep D hd d hh,rep_sub,rep_sub,P.pull_rep D hd d hh,P.pull_rep D hd d hh]
  rfl

theorem pull_zero (u : D.core.XSpace δ) : P.pull D hd d 0 u = u := by
  apply rep_injective D hd d
  rw [P.pull_rep D hd d P.small_zero]
  funext y
  by_cases hy : y ∈ P.patch
  · rw [Function.comp_apply,P.onLabels_in _ hy,P.move_zero,(label S i).left_inv hy.1]
  · rw [Function.comp_apply,P.onLabels_off _ hy]

theorem pull_read (hh : P.small h) (u : D.core.XSpace δ) (hx : x ∈ P.O) :
    read S i (rep D hd d (P.pull D hd d h u)) x =
      read S i (rep D hd d u) (P.move h x) := by
  rw [P.pull_rep D hd d hh]
  exact congrArg (rep D hd d u) (P.onLabels_symm (P.move h) hx)

theorem pull_center (hh : P.small h) (u : D.core.XSpace δ) :
    rep D hd d (P.pull D hd d h u) ((label S i).symm P.x₀) =
      rep D hd d u ((label S i).symm (P.x₀+h)) := by
  rw [P.pull_rep D hd d hh,Function.comp_apply,P.onLabels_symm _ P.center,P.move_center]

theorem pull_off (hh : P.small h) (u : D.core.XSpace δ) {y : Y} (hy : y ∉ P.patch) :
    rep D hd d (P.pull D hd d h u) y = rep D hd d u y := by
  rw [P.pull_rep D hd d hh,Function.comp_apply,P.onLabels_off _ hy]

theorem pull_outside (hh : P.small h) (u : D.core.XSpace δ) {y : Y}
    (hy : y ∉ (label S i).symm '' tsupport P.η) :
    rep D hd d (P.pull D hd d h u) y = rep D hd d u y := by
  rw [P.pull_rep D hd d hh,Function.comp_apply,
    P.onLabels_outside (fun _ => P.move_off h) hy]

end Curvature.Graph.Heights.Ball
