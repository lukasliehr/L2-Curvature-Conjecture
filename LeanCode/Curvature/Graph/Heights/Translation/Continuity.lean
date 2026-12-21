import Curvature.Graph.Heights.Translation.Lift
import Curvature.Graph.Heights.Translation.Joint

/-!
# Continuity of the lifted translations in the graph domain

Control the entire partition norm at a fixed height using strong
L⁴ convergence of each jet. For joint convergence only the difference
of the input heights needs the common bound.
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

theorem pull_change_bound :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ h, P.small h → ‖h‖ ≤ 1 → ∀ u : D.core.XSpace δ,
      ‖P.pull D hd d h u - u‖ₑ ≤ B * ‖u‖ₑ := by
  obtain ⟨C,hC,hb⟩ := P.localSize_uniform D hd d
  refine ⟨(P.lifts D hd d).choose * C,
    ENNReal.mul_lt_top (P.lifts D hd d).choose_spec.1 hC,fun h hh hn u => ?_⟩
  rw [mul_assoc]
  exact (P.pull_error D hd d hh u).trans (mul_le_mul_right (hb _ hh hn u) _)

theorem pull_limit (u : D.core.XSpace δ) :
    Tendsto (fun h => ‖P.pull D hd d h u - u‖ₑ) (𝓝 0) (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (P.localSize_limit D hd d u)
    (.inr (P.lifts D hd d).choose_spec.1.ne)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) (P.small_nhds.mono fun _ hh => P.pull_error D hd d hh u)

theorem pull_tendsto (u : D.core.XSpace δ) :
    Tendsto (fun h => P.pull D hd d h u) (𝓝 0) (𝓝 u) :=
  tendsto_iff_enorm_sub_tendsto_zero.mpr (P.pull_limit D hd d u)

theorem pull_joint {v : ℝ → D.core.XSpace δ} {s₀ : ℝ} (hv : ContinuousAt v s₀) :
    ContinuousAt (fun z : ℝ × X => P.pull D hd d z.2 (v z.1)) (s₀,0) := by
  obtain ⟨C,hC,hb⟩ := P.pull_change_bound D hd d
  exact P.joint_limit (V := D.core.XSpace δ) (A := P.pull D hd d)
    (P.pull_zero D hd d) (fun _ => P.pull_sub D hd d) hC.ne hb (P.pull_limit D hd d) hv

end Curvature.Graph.Heights.Ball
