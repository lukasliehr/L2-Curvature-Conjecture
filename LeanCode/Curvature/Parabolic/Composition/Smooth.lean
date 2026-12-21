import Curvature.Parabolic.Composition.ParamNear
import Curvature.Parabolic.Composition.Derivative.Induction

/-!
# Smooth dependence on the parameter and the Sobolev input

For Lemma 20.9 estimate the variation of the coefficients at
the new input, then vary the input at the old parameter. Apply
the evaluated derivative formula simultaneously to all rows.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition
open Sobolev (Domain axis directional coordinateDirections MultiIndex)

open Sobolev (Hs)
open Sobolev.Product (size H4 four_gt uniform)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {G : Domain d → X × Z → ℝ} {P : Set (Domain d)}
    {y₀ y₁ : X} {r : ℝ} {μ : Domain d}

theorem Static.continuous {F : X × Z → ℝ} (h : Static F y₀ y₁ r) :
    Continuous h.value := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let R := ‖q‖+1
  let ρ := uniform q+1
  have hr : 0 < R := by unfold R; positivity
  have hp : 0 < ρ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hu : Continuous (uniform (E := Z)) := (Hs.representativeMap four_gt).continuous.norm
  let L := Static.cost (Γ F 5 ρ).toReal r R
  have ht : Tendsto (fun p : H4 Z => L * ‖p-q‖) (𝓝 q) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := q))).norm.const_mul L).tendsto q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖q‖)),
    (hu.tendsto q).eventually (gt_mem_nhds (lt_add_one (uniform q)))] with p hp₁ hp₂
  exact h.open_difference hp ENNReal.toReal_nonneg hr
    (bound_gamma h.smooth h.exterior h.outside 5 ρ) hp₂ hp₁ (lt_add_one _) (lt_add_one _)

namespace Param
variable (h : Param G P y₀ y₁ r) {ν : Domain d}

theorem variation {z : Domain d × H4 Z} (hz : z.1 ∈ P) :
    Tendsto (fun w : Domain d × H4 Z => h.value w - (h.static hz).value w.2)
      (𝓝 z) (𝓝 0) := by
  let R := ‖z.2‖ + 1
  let ρ := uniform z.2 + 1
  have hr : 0 < R := by unfold R; positivity
  have hp : 0 < ρ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hu : Continuous (fun w : Domain d × H4 Z => uniform w.2) :=
    (Hs.representativeMap four_gt).continuous.norm.comp continuous_snd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : Continuous (fun a => Static.cost a r R) := by unfold Static.cost; fun_prop
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), Static.cost a r R < ε :=
    (hc.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by simpa [Static.cost] using hε))
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and hs).exists
  have ha₀ : 0 < a := ha
  have hv := h.nearby_bound hz 4 ρ ha₀
  filter_upwards [(continuous_fst.tendsto z).eventually (h.isOpen.eventually_mem hz),
    (continuous_fst.tendsto z).eventually hv,
    (continuous_snd.norm.tendsto z).eventually (gt_mem_nhds (lt_add_one ‖z.2‖)),
    (hu.tendsto z).eventually (gt_mem_nhds (lt_add_one (uniform z.2)))] with w hw hd hn hm
  rw [dist_zero_right,h.value_eq hw,← h.sub_value hw hz]
  exact ((h.sub_static hw hz).open_bound hp ha₀.le hr hd hm hn).trans_lt ha'

theorem continuous : ContinuousOn h.value (P ×ˢ univ) := by
  intro z hz
  have hh := (h.variation hz.1).add (((h.static hz.1).continuous.comp continuous_snd).tendsto z)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at hh
  rw [← h.value_eq hz.1] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem contDiff : ContDiffOn ℝ ∞ h.value (P ×ˢ univ) := h.induction fun _ e => e.continuous

theorem hasDerivative {z : Domain d × H4 Z} (hz : z.1 ∈ P) :
    HasFDerivAt h.value (h.differential z) z :=
  h.derivative (fun _ e => e.continuous) hz

end Param
end Curvature.Parabolic.Composition
