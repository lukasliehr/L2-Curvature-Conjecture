import Curvature.Initial.PacketInput.Profile
import Curvature.Initial.AngularChain.Calculus

/-!
# Derivative bounds for a fixed scalar profile

Lemma `st:scalar-assembly:selected-packet:words`. Choose all
profile constants on the fixed compact convex state set, before
the metric, direction or size of the input is specified.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Control (W : X → ℝ) (B : Set X) (K : ℝ) : Prop where
  convex : Convex ℝ B
  one : 1 ≤ K
  smooth : ∀ z ∈ B, ContDiffAt ℝ ∞ W z
  value : ∀ z ∈ B, ‖W z‖ ≤ K
  first : ∀ z ∈ B, ‖fderiv ℝ W z‖ ≤ K
  second : ∀ z ∈ B, ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ K

theorem make_control {W : X → ℝ} {B O : Set X} (hcpt : IsCompact B)
    (hcv : Convex ℝ B) (ho : IsOpen O) (hs : B ⊆ O) (h : ContDiffOn ℝ ∞ W O) :
    ∃ K : ℝ, Control W B K := by
  have hd := h.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  have he := hd.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  obtain ⟨A,ha⟩ := hcpt.exists_bound_of_continuousOn (h.continuousOn.mono hs)
  obtain ⟨B₀,hb⟩ := hcpt.exists_bound_of_continuousOn (hd.continuousOn.mono hs)
  obtain ⟨C,hc⟩ := hcpt.exists_bound_of_continuousOn (he.continuousOn.mono hs)
  exact ⟨max 1 (max A (max B₀ C)),hcv,le_max_left ..,fun z hz => h.contDiffAt (ho.mem_nhds (hs hz)),
    fun z hz => (ha z hz).trans ((le_max_left ..).trans (le_max_right ..)),
    fun z hz => (hb z hz).trans (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)),
    fun z hz => (hc z hz).trans (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))⟩

theorem control (W : Word) : ∃ K : ℝ, Control W.value State.B K := by
  obtain ⟨O,ho,hs,h⟩ := W.profile.smooth
  exact make_control State.compact State.convex ho hs h

namespace Control
variable {W : X → ℝ} {B : Set X} {K : ℝ} (h : Control W B K)
include h

theorem pos : 0 < K := zero_lt_one.trans_le h.one

theorem diff {z : X} (hz : z ∈ B) : DifferentiableAt ℝ W z :=
  (h.smooth z hz).differentiableAt (by simp)

theorem diff' {z : X} (hz : z ∈ B) : DifferentiableAt ℝ (fderiv ℝ W) z :=
  ((h.smooth z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

theorem increment {z y : X} (hz : z ∈ B) (hy : y ∈ B) :
    ‖W z - W y‖ ≤ K * ‖z-y‖ :=
  h.convex.norm_image_sub_le_of_norm_fderiv_le (fun _ hw => h.diff hw) h.first hy hz

theorem increment' {z y : X} (hz : z ∈ B) (hy : y ∈ B) :
    ‖fderiv ℝ W z - fderiv ℝ W y‖ ≤ K * ‖z-y‖ :=
  h.convex.norm_image_sub_le_of_norm_fderiv_le (fun _ hw => h.diff' hw) h.second hy hz

theorem first_apply {z : X} (hz : z ∈ B) (v : X) :
    ‖fderiv ℝ W z v‖ ≤ K * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
    (h.first z hz) (norm_nonneg _))

theorem second_apply {z : X} (hz : z ∈ B) (v w : X) :
    ‖fderiv ℝ (fderiv ℝ W) z v w‖ ≤ K * ‖v‖ * ‖w‖ :=
  (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (h.second z hz) (norm_nonneg _))) (norm_nonneg _))

theorem corrected {Z : Space → X} {x : Space} (hz : Z x ∈ B)
    (hs : ContDiffAt ℝ ∞ Z x) (v w c : Space) :
    ‖fderiv ℝ (fderiv ℝ (W ∘ Z)) x v w - fderiv ℝ (W ∘ Z) x c‖ ≤
      K * ‖fderiv ℝ Z x v‖ * ‖fderiv ℝ Z x w‖ +
      K * ‖fderiv ℝ (fderiv ℝ Z) x v w - fderiv ℝ Z x c‖ := by
  have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  rw [AngularChain.corrected ((h.smooth _ hz).of_le hn) (hs.of_le hn)]
  exact (norm_add_le ..).trans (add_le_add (h.second_apply hz ..) (h.first_apply hz _))

theorem mixed {Z Y : Space → X} {x : Space} (hz : Z x ∈ B)
    (hs : DifferentiableAt ℝ Z x) (ht : DifferentiableAt ℝ Y x) :
    ‖fderiv ℝ (fun y => fderiv ℝ W (Z y) (Y y)) x‖ ≤
      K * ‖fderiv ℝ Y x‖ + K * ‖fderiv ℝ Z x‖ * ‖Y x‖ := by
  have hd := (((h.diff' hz).hasFDerivAt.comp x hs.hasFDerivAt).clm_apply ht.hasFDerivAt)
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := h.pos; positivity) fun v => ?_
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  change ‖fderiv ℝ W (Z x) (fderiv ℝ Y x v) +
    fderiv ℝ (fderiv ℝ W) (Z x) (fderiv ℝ Z x v) (Y x)‖ ≤ _
  rw [add_mul]
  refine (norm_add_le ..).trans (add_le_add ((h.first_apply hz _).trans ?_)
    ((h.second_apply hz ..).trans ?_))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) h.pos.le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_opNorm _ _) h.pos.le) (norm_nonneg _)).trans_eq (by ring)

end Control
end Curvature.Initial.SmoothProfile
