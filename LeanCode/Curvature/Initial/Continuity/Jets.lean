import Curvature.Initial.Continuity.Smooth

/-!
# Inverse jets on the closed strip

For `st:initial-cont:setting` (A3), every Cartesian word differentiates
the inverse on the open image and extends continuously to both faces.
At an initial singleton use the same local inverse calculation just
to the right, where the parent speed is positive near the chosen point.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Prefix
open Parabolic.Graph
open Sobolev (directional)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {f dt : Label → ℝ} {w : Label} (h : Prefix b f dt)

private theorem word {U : Set Ambient} {F : Ambient → E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ F U) (l : List Ambient) : ContDiffOn ℝ ∞ (directional l F) U := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    rw [directional]
    exact (ih.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem transfer {J : Set Label} {U : Set Ambient} {F : Ambient → E} {V : Label → E}
    (hj : IsOpen J) (hi : J ⊆ box h.cap) (hp : ∀ z ∈ J, dt z ≠ 0)
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo (Φ f) J U)
    (he : EqOn V (F ∘ Φ f) J) (l : List Ambient) :
    EqOn (jet h.cap f dt V l) (directional l F ∘ Φ f) J := by
  induction l with
  | nil => exact he
  | cons v l ih =>
    intro z hz
    have hu := ((word ho hf l).contDiffAt (ho.mem_nhds (hm hz))).differentiableAt (by simp)
    have hd := (h.graph_smooth.differentiableOn (by simp) _ (hi hz)).hasFDerivWithinAt
    have h₁ := ih.eventuallyEq_of_mem (hj.mem_nhds hz)
    change fderivWithin ℝ (jet _ _ _ _ l) (box h.cap) z (direction _ _ _ v) = _
    rw [h₁.fderivWithin_eq_of_nhds,
      (hu.hasFDerivAt.comp_hasFDerivWithinAt z hd).fderivWithin (box_unique h.cap_pos z (hi hz)),
      ContinuousLinearMap.comp_apply,h.inverse_direction_at (hi hz) (hp _ hz)]
    rfl

theorem open_jets (l : List Ambient) {V : Label → E} (hv : ContDiffOn ℝ ∞ V (box h.cap))
    (hw : w ∈ strip (Ioo (-2) b)) :
    jet h.cap f dt V l w =
      directional l (V ∘ labels (times b) f) (Φ f w) := by
  have hi : strip (Ioo (-2) b) ⊆ box b := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have ho := h.rising.open_image
  have he : EqOn (labels (times b) f) (labels (Ioo (-2) b) f) (Parabolic.Graph.image (Ioo (-2) b) f) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [h.inverse (hi hz),h.rising.time.labels_left h.rising.positive hz]
  have hc := h.rising.smooth_labels.congr he
  refine h.transfer h.rising.open_strip (hi.trans (box_mono h.le_cap))
    (fun z hz => (h.positive _ (hi hz)).ne') ho (hv.comp hc ?_) (mapsTo_image _ _) ?_ l hw
  · intro x hx
    rw [he hx]
    exact box_mono h.le_cap (hi (labels_mem hx))
  · intro z hz
    simp only [Function.comp_apply,h.inverse (hi hz)]

theorem jets_on_region (l : List Ambient) {V : Label → E} (hv : ContDiffOn ℝ ∞ V (box h.cap)) :
    ContinuousOn (jet h.cap f dt V l ∘ labels (times b) f) (region b f) :=
  (h.continuous_jet hv l).comp h.continuous_inverse fun _ hx => labels_mem hx

theorem speed_near (hw : w ∈ box b) :
    ∀ᶠ z in 𝓝[strip (Ioo (-2) h.cap)] w, 0 < dt z := by
  have hp := (h.smooth_dt.continuousOn w (box_mono h.le_cap hw)).eventually
    (lt_mem_nhds (h.positive w hw))
  exact hp.filter_mono (nhdsWithin_mono _ (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))

theorem approaches (hw : w ∈ box b) : NeBot (𝓝[strip (Ioo (-2) h.cap)] w) := by
  rw [← mem_closure_iff_nhdsWithin_neBot,strip,closure_prod_eq,closure_Ioo h.cap_pos.ne,closure_univ]
  exact box_mono h.le_cap hw

end Curvature.Initial.Continuity.Prefix
