import Curvature.Initial.Double.Coordinates

/-!
# Tangent velocities on the level surface

Definition 62.1(1), `st:initial-dd:setting`. The chosen coordinate
chart works at every point of its open source. A tangent velocity
in the level coordinate is realized by a straight line in the
chart and pulled back by its C³ inverse.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Double.Phase
open Parabolic.Graph (Ambient)
open Sobolev (axis)

variable {M : Metric} {p : Phase M} {x y : Ambient} {j : Fin 3}
    {e : OpenPartialHomeomorph Ambient Ambient}

namespace ChartAt
variable (h : p.ChartAt x j e)
include h

theorem derivative (hy : y ∈ e.source) :
    fderiv ℝ e y = replace (fderiv ℝ p.u y) j := by
  rw [h.same,p.coordinates_deriv j (h.inside hy).1]

theorem forward_diff (hy : y ∈ e.source) : DifferentiableAt ℝ e y :=
  (h.forward.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt (by norm_num)

theorem inverse_diff (hy : y ∈ e.source) : DifferentiableAt ℝ e.symm (e y) :=
  (h.backward.contDiffAt (e.open_target.mem_nhds (e.map_source hy))).differentiableAt (by norm_num)

theorem left (hy : y ∈ e.source) (v : Ambient) :
    fderiv ℝ e.symm (e y) (fderiv ℝ e y v) = v := by
  have he : e.symm ∘ e =ᶠ[𝓝 y] id := (e.open_source.eventually_mem hy).mono fun _ hz =>
    e.left_inv hz
  have hd := ((h.inverse_diff hy).hasFDerivAt.comp y (h.forward_diff hy).hasFDerivAt).fderiv
  rw [he.fderiv_eq,fderiv_id] at hd
  exact DFunLike.congr_fun hd.symm v

theorem right (hy : y ∈ e.source) (w : Ambient) :
    fderiv ℝ e y (fderiv ℝ e.symm (e y) w) = w := by
  have he : e ∘ e.symm =ᶠ[𝓝 (e y)] id :=
    (e.open_target.eventually_mem (e.map_source hy)).mono fun _ hz => e.right_inv hz
  have hd := ((h.forward_diff (e.map_target (e.map_source hy))).hasFDerivAt.comp
    (e y) (h.inverse_diff hy).hasFDerivAt).fderiv
  rw [he.fderiv_eq,fderiv_id,e.left_inv hy] at hd
  exact DFunLike.congr_fun hd.symm w

theorem inverse_formula (hy : y ∈ e.source) (w : Ambient) :
    fderiv ℝ e.symm (e y) w = recover (fderiv ℝ p.u y) j w := by
  have hr := h.right hy w
  rw [h.derivative hy] at hr
  exact (recover_replace (h.inside hy).2 _).symm.trans (congrArg (recover _ _) hr)

theorem level_coordinate {c : ℝ} (hy : y ∈ e.source) :
    y ∈ p.level c ↔ e y j = c := by
  have hm := (h.inside hy).1
  rw [h.same,p.coordinates_apply j hm,if_pos rfl]
  exact and_iff_right hm

theorem velocity (v : Ambient) (hv : v ∈ p.plane x) :
    ∃ γ : ℝ → Ambient, γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ p.level (p.u x) := by
  let w := fderiv ℝ e x v
  have hw : w j = 0 := by
    unfold w
    rw [h.derivative h.mem,replace_apply,if_pos rfl]
    exact hv
  let l (t : ℝ) := e x + t • w
  have h₀ : l 0 = e x := by simp [l]
  have hl : HasDerivAt l w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (e x)
  have he : DifferentiableAt ℝ e.symm (l 0) := h₀.symm ▸ h.inverse_diff h.mem
  refine ⟨e.symm ∘ l,by rw [Function.comp_apply,h₀,e.left_inv h.mem],?_,?_⟩
  · have hd := he.hasFDerivAt.comp_hasDerivAt 0 hl
    rw [h₀,show w = fderiv ℝ e x v from rfl,h.left h.mem] at hd
    exact hd
  · have hm : l 0 ∈ e.target := h₀.symm ▸ e.map_source h.mem
    filter_upwards [hl.continuousAt.eventually (e.open_target.eventually_mem hm)] with t ht
    rw [Function.comp_apply,h.level_coordinate (e.map_target ht),e.right_inv ht]
    have hj : e x j = p.u x := (h.level_coordinate h.mem).mp ⟨(h.inside h.mem).1,rfl⟩
    simp [l,hw,hj]

end ChartAt

theorem tangent_iff (hx : x ∈ M.Ω) (v : Ambient) :
    (∃ γ : ℝ → Ambient, γ 0 = x ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ p.level (p.u x)) ↔ v ∈ p.plane x := by
  constructor
  · rintro ⟨γ,h₀,hd,hl⟩
    have hu := (p.diff (x := γ 0) (by rwa [h₀])).hasFDerivAt.comp_hasDerivAt 0 hd
    have he : p.u ∘ γ =ᶠ[𝓝 (0:ℝ)] fun _ => p.u x := hl.mono fun _ ht => ht.2
    have hh := hu.unique ((hasDerivAt_const (0:ℝ) (p.u x)).congr_of_eventuallyEq he)
    rw [h₀] at hh
    exact hh
  · obtain ⟨j,e,h⟩ := p.chart_at hx
    exact h.velocity v

end Curvature.Initial.Double.Phase
