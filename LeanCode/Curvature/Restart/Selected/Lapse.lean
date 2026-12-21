import Curvature.Restart.Selected.Lapse.Deviation
import Curvature.WaveAtlas.EndCaps
import Curvature.Green.Conventions.Distance

/-!
# Lapse normalization at infinity in a selected wave chart

For `st:fd205-2:selected` the time can be any function of the
labels in the strip. Use the complete end chart for the compact
sets removed in the limit. No continuity of the height is needed
for the uniform inverse-entry bound.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open Weighted (exterior weight)
open Einstein (point Sym eta)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S₃" => 𝓘(ℝ,X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

namespace Selected

theorem error (s : Z.params.interval) (hs : s.val ∈ Graph.Strip.times Z)
    {y : Y} (hy : y ∈ Z.E.Φ.source) (hr : 3*Z.params.R' < ‖Z.E.Φ y‖) :
    |(((O.charts α).d.n (s.val,y))^2)⁻¹ - 1| ≤
      Weighted.ExteriorMetric.constant * Z.c.C ^ 2 / √(‖Z.E.Φ y‖ - Z.params.R'/2) := by
  let x := Z.E.Φ y
  let z := Graph.Strip.spatial O α none (s.val,x)
  have hx : x ∈ Graph.Labels.extended Z.selection none :=
    show 3*Z.params.R'-1 < ‖Z.E.Φ y‖ by linarith
  have hz : z ∈ exterior (2*Z.params.R') := Graph.Strip.on_end O α hs hx
  have hg : (O.charts α).globalWave.G (point s.val z) =
      Graph.Strip.matrix O α none (Graph.Strip.path O α none (s.val,x)) :=
    (O.charts α).global_metric s z hz
  have hn : Graph.FirstJets.ν O α none (s.val,x) = (O.charts α).d.n (s.val,y) := by
    change (O.charts α).d.n (s.val,Z.E.Φ.symm (Z.E.Φ y)) = _
    rw [Z.E.Φ.left_inv hy]
  have hb := time_entry O α s hz
  rw [hg,Graph.FirstJets.inverse_time O α none hs hx,hn,neg_add_eq_sub,abs_sub_comm] at hb
  have hl : ‖Z.E.Φ y‖ - Z.params.R'/2 ≤ weight z := by
    have hu : ‖z-x‖ ≤ Z.params.R'/8 :=
      (Graph.Strip.displacement O α none hs x).1.trans (Graph.Strip.bounds Z).2.2.2.1
    rw [norm_sub_rev] at hu
    change ‖x‖ - _ ≤ _
    exact le_trans (by linarith [norm_sub_norm_le x z,Z.params.end_pos]) (Weighted.norm_le_weight z)
  have hp : 0 < ‖Z.E.Φ y‖ - Z.params.R'/2 := by linarith [Z.params.end_pos]
  exact hb.trans (div_le_div_of_nonneg_left
    (mul_nonneg Weighted.ExteriorMetric.constant_pos.le (sq_nonneg _))
    (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hl))

end Selected

theorem selected_nu (f : Y → Z.params.interval)
    (ht : ∀ y, (f y).val ∈ Graph.Strip.times Z) :
    Tendsto (fun y => (((O.charts α).d.n ((f y).val,y))^2)⁻¹) (cocompact Y) (𝓝 1) := by
  rw [Green.cocompact_iff]
  intro ε hε
  let C := Weighted.ExteriorMetric.constant * Z.c.C ^ 2
  let H := max (3*Z.params.R') ((C/ε)^2 + Z.params.R'/2)
  refine ⟨Green.endCap Z.E.Φ H,Z.E.compact_cap H,fun y hy => ?_⟩
  have h : y ∈ Green.endTail Z.E.Φ H := not_not.mp hy
  have hr : H < ‖Z.E.Φ y‖ := h.2
  have ha := (le_max_left _ _).trans_lt hr
  have hb : (C/ε)^2 < ‖Z.E.Φ y‖ - Z.params.R'/2 :=
    lt_sub_iff_add_lt.mpr ((le_max_right _ _).trans_lt hr)
  have hp := Real.sqrt_pos.mpr ((sq_nonneg _).trans_lt hb)
  refine (Selected.error O α _ (ht y) h.1 ha).trans_lt ((div_lt_iff₀ hp).mpr ?_)
  rw [mul_comm ε]
  exact (div_lt_iff₀ hε).mp (Real.lt_sqrt_of_sq_lt hb)

theorem selected_lapse (f : Y → Z.params.interval)
    (ht : ∀ y, (f y).val ∈ Graph.Strip.times Z) :
    Tendsto (fun y => (O.charts α).d.n ((f y).val,y)) (cocompact Y) (𝓝 1) := by
  have hn := ((selected_nu O α f ht).inv₀ one_ne_zero).sqrt
  have hp (y : Y) := ((O.charts α).d.positive _ (f y).property y).le
  simpa only [inv_inv,Real.sqrt_sq (hp _),inv_one,Real.sqrt_one] using hn

end Curvature.Restart
