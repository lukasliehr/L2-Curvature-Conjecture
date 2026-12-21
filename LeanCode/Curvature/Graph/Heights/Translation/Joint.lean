import Curvature.Graph.Heights.Translation.Bounds

/-!
# Joint continuity from a common bound and fixed-input convergence

The parameter-dependent operator is used on the varying difference
only through its uniform bound. Convergence of the translation is
needed at the one fixed input at the centre.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

variable {V : Type*} [NormedAddCommGroup V]

theorem joint_limit {A : X → V → V} (hz : ∀ u, A 0 u = u)
    (hsub : ∀ h, P.small h → ∀ u v, A h (u-v) = A h u - A h v)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ h, P.small h → ‖h‖ ≤ 1 → ∀ u, ‖A h u - u‖ₑ ≤ C * ‖u‖ₑ)
    (ht : ∀ u, Tendsto (fun h => ‖A h u - u‖ₑ) (𝓝 0) (𝓝 0))
    {v : ℝ → V} {s : ℝ} (hv : ContinuousAt v s) :
    ContinuousAt (fun z : ℝ × X => A z.2 (v z.1)) (s,0) := by
  rw [ContinuousAt,tendsto_iff_enorm_sub_tendsto_zero]
  dsimp only
  rw [hz]
  have ha : Tendsto (fun z : ℝ × X => ‖v z.1-v s‖ₑ) (𝓝 (s,0)) (𝓝 0) :=
    (tendsto_iff_enorm_sub_tendsto_zero.mp hv).comp continuousAt_fst
  have hh := (ENNReal.Tendsto.const_mul ha (.inr (ENNReal.add_ne_top.mpr
    ⟨hC,ENNReal.one_ne_top⟩))).add ((ht (v s)).comp continuousAt_snd)
  rw [mul_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => zero_le) ?_
  have hs : Tendsto (fun z : ℝ × X => z.2) (𝓝 (s,0)) (𝓝 0) := continuousAt_snd
  have hn : ∀ᶠ h : X in 𝓝 0, ‖h‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0:X) zero_lt_one] with h hh
    exact (mem_ball_zero_iff.mp hh).le
  have hsmall : ∀ᶠ z : ℝ × X in 𝓝 (s,0), P.small z.2 ∧ ‖z.2‖ ≤ 1 :=
    hs.eventually (P.small_nhds.and hn)
  filter_upwards [hsmall] with z h
  let u := v z.1 - v s
  have he : A z.2 (v z.1) - v s =
      (A z.2 u - u + u) + (A z.2 (v s) - v s) := by
    rw [sub_add_cancel,hsub _ h.1]
    abel
  simp only [Function.comp_apply,he,add_mul,one_mul]
  exact (enorm_add_le _ _).trans (add_le_add
    ((enorm_add_le _ _).trans (add_le_add (hb _ h.1 h.2 u) le_rfl)) le_rfl)

end Curvature.Graph.Heights.Ball
