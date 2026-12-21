import Curvature.Introduction.Development.VolumeUpper
import Curvature.Harmonic.CompactBalls

/-!
# Uniform comparison of a continuous family of metrics

For `st:fd208-1:core-balls`, normalize the metric at one base point
and time. In the same chart, both quadratic forms are close to the
identity near this point. Compactness makes the time neighbourhood
uniform on a set containing the unit balls of all the chosen centres.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.volumeRadius
open Harmonic (X metricMatrix metric_quadratic)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {T : Type*} [TopologicalSpace T] {G : T → BilinearField I M}
    {α : ℝ} {C : Set M}

/-- Joint continuity of the spatial metric entries, in any smooth
chart and with the relative topology on the parameter space. -/
def JointlyContinuous (G : T → BilinearField I M) : Prop :=
  ∀ χ ∈ maximalAtlas I ∞ M,
    ContinuousOn (fun z : T × X => metricMatrix χ (G z.1) z.2) (univ ×ˢ χ.target)

private theorem local_comparison (hG : ∀ s, IsRiemannian I (G s)) (hj : JointlyContinuous G)
    (s : T) (x : M) (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ z : T × M in 𝓝 (s,x), ∀ v, (1-α)^2 * G s z.2 v v ≤ G z.1 z.2 v v ∧
      (1-α)^2 * G z.1 z.2 v v ≤ G s z.2 v v := by
  obtain ⟨χ,hχ,hx,h₀,he⟩ := Harmonic.PositiveRadius.centered_chart (hG s) x
  have hc : ContinuousAt (fun z : T × X => metricMatrix χ (G z.1) z.2) (s,χ x) :=
    (hj χ hχ).continuousAt ((isOpen_univ.prod χ.open_target).mem_nhds
      ⟨mem_univ _,χ.map_source hx⟩)
  have hc' : ContinuousAt (fun z : T × M => χ z.2) (s,x) :=
    (χ.continuousAt hx).comp (x := (s,x)) continuousAt_snd
  have h₁ : ContinuousAt (fun z : T × M => metricMatrix χ (G z.1) (χ z.2)) (s,x) :=
    hc.comp (x := (s,x)) (f := fun z : T × M => (z.1,χ z.2)) (continuousAt_fst.prodMk_nhds hc')
  have h₂ : ContinuousAt (fun z : T × M => metricMatrix χ (G s) (χ z.2)) (s,x) :=
    hc.comp (x := (s,x)) (f := fun z : T × M => (s,χ z.2)) (continuousAt_const.prodMk_nhds hc')
  have hl : ∀ᶠ z : T × M in 𝓝 (s,x), ‖metricMatrix χ (G z.1) (χ z.2) - 1‖ < α :=
    (h₁.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [h₀,he] using ha))
  have hr : ∀ᶠ z : T × M in 𝓝 (s,x), ‖metricMatrix χ (G s) (χ z.2) - 1‖ < α :=
    (h₂.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [h₀,he] using ha))
  filter_upwards [hl,hr,continuousAt_snd.preimage_mem_nhds (χ.open_source.mem_nhds hx)]
    with z h₃ h₄ hz
  intro v
  let w := Atlas.differential hχ (show z.2 ∈ χ.source from hz) v
  have h (a : T) (hnear : ‖metricMatrix χ (G a) (χ z.2) - 1‖ < α) :
      (1-α)*‖w‖^2 ≤ G a z.2 v v ∧ G a z.2 v v ≤ (1+α)*‖w‖^2 := by
    have H := Harmonic.Finish.close_bounds hnear.le w
    rw [metric_quadratic,Atlas.coefficients_apply hχ (show z.2 ∈ χ.source from hz)] at H
    simpa only [w,ContinuousLinearEquiv.symm_apply_apply] using H
  have hu : (1-α)^2 * ((1+α) * ‖w‖^2) ≤ (1-α) * ‖w‖^2 := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (sq_nonneg α)]
  exact ⟨(mul_le_mul_of_nonneg_left (h s h₄).2 (sq_nonneg _)).trans (hu.trans (h z.1 h₃).1),
    (mul_le_mul_of_nonneg_left (h z.1 h₃).2 (sq_nonneg _)).trans (hu.trans (h s h₄).1)⟩

theorem uniform_comparison (hG : ∀ s, IsRiemannian I (G s)) (hj : JointlyContinuous G)
    (s : T) (hC : IsCompact C) (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ t in 𝓝 s, ∀ x ∈ C, ∀ v, (1-α)^2 * G s x v v ≤ G t x v v ∧
      (1-α)^2 * G t x v v ≤ G s x v v := by
  let P := {z : T × M | ∀ v, (1-α)^2 * G s z.2 v v ≤ G z.1 z.2 v v ∧
    (1-α)^2 * G z.1 z.2 v v ≤ G s z.2 v v}
  have hm : {s} ×ˢ C ⊆ interior P := by
    rintro ⟨t,x⟩ ⟨(rfl : t = s),_⟩
    exact mem_interior_iff_mem_nhds.mpr (local_comparison hG hj t x ha ha')
  obtain ⟨U,V,ho,_,hs,hv,h⟩ := generalized_tube_lemma isCompact_singleton hC isOpen_interior hm
  exact (ho.eventually_mem (hs (mem_singleton _))).mono fun t ht x hx =>
    interior_subset (h (a := (t,x)) ⟨ht,hv hx⟩)

theorem compact_buffer [T2Space M] {g : BilinearField I M} (hg : IsRiemannian I g)
    (hc : hg.LengthComplete) (hC : IsCompact C) :
    ∃ D : Set M, IsCompact D ∧ ∀ x ∈ C, hg.spatialBall x 1 ⊆ D := by
  refine hC.induction_on (p := fun W => ∃ D : Set M, IsCompact D ∧
    ∀ x ∈ W, hg.spatialBall x 1 ⊆ D) ⟨∅,isCompact_empty,by simp⟩ ?_ ?_ ?_
  · rintro U V huv ⟨D,hD,h⟩
    exact ⟨D,hD,fun x hx => h x (huv hx)⟩
  · rintro U V ⟨D,hD,h⟩ ⟨E,hE,h'⟩
    refine ⟨D ∪ E,hD.union hE,fun x hx => ?_⟩
    rcases hx with hx|hx
    · exact (h x hx).trans subset_union_left
    · exact (h' x hx).trans subset_union_right
  intro x _
  have hx : x ∈ hg.spatialBall x 1 := by
    letI : EMetricSpace M := hg.emetric
    change hg.edist x x < ENNReal.ofReal 1
    rw [show hg.edist x x = 0 from edist_self x,ENNReal.ofReal_one]
    exact zero_lt_one
  refine ⟨hg.spatialBall x 1,mem_nhdsWithin_of_mem_nhds ((hg.isOpen_spatialBall x 1).mem_nhds hx),
    _,hg.compact_length_ball hc x (by norm_num : (0:ℝ) ≤ 2),fun y hy z hz => ?_⟩
  have h₁ : hg.edist x y < ENNReal.ofReal 1 := hy
  have h₂ : hg.edist y z < ENNReal.ofReal 1 := hz
  exact ((hg.edist_triangle x y z).trans (add_le_add h₁.le h₂.le)).trans_eq (by norm_num)

end Curvature.volumeRadius
