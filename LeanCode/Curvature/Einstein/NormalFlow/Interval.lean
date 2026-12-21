import Curvature.Einstein.NormalFlow.Field
import Curvature.Calculus.ClosedFlow.Continuation
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Continuation on the prescribed normal-flow cylinder

For `st:einstein-c:flow`, both directions use the same compact
closed ball and the same closed interval between the initial and
final times. Extended distance treats the entire spatial space.
-/

open Filter Module Set Metric
open scoped ENNReal Matrix.Norms.L2Operator ContDiff Topology Real
noncomputable section

namespace Curvature.Einstein.NormalFlow
open Sobolev (axis)
open CanonicalSlab (metric_pair)

open Optical

/-- Points strictly more than δ from the complement, including
the case where the complement is empty. -/
def eroded (U : Set SpatialVector) (δ : ℝ) :=
  {x | ENNReal.ofReal δ < infEDist x Uᶜ}

theorem eroded_open (U : Set SpatialVector) (δ : ℝ) : IsOpen (eroded U δ) :=
  isOpen_lt continuous_const continuous_infEDist

@[simp] theorem eroded_univ (δ : ℝ) : eroded univ δ = univ := by
  ext x
  simp [eroded,ENNReal.ofReal_lt_top]

theorem eroded_subset (U : Set SpatialVector) (δ : ℝ) : eroded U δ ⊆ U := by
  intro x hx
  by_contra hn
  have he := infEDist_zero_of_mem (show x ∈ Uᶜ from hn)
  exact (not_lt_of_ge (he.trans_le (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal δ))) hx

theorem eroded_ball {U : Set SpatialVector} {δ : ℝ} {x : SpatialVector}
    (hx : x ∈ eroded U δ) : closedBall x δ ⊆ U := by
  intro y hy
  by_contra hn
  have h := infEDist_le_edist_of_mem (x := x) (show y ∈ Uᶜ from hn)
  rw [edist_dist,dist_comm] at h
  exact (not_lt_of_ge (h.trans (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy)))) hx

theorem eroded_shift {U : Set SpatialVector} {δ : ℝ} {x y : SpatialVector}
    (hd : ‖x - y‖ ≤ δ) (hy : y ∈ eroded U (2*δ)) : x ∈ eroded U δ := by
  change ENNReal.ofReal δ < infEDist x Uᶜ
  have hδ := (norm_nonneg _).trans hd
  by_contra! h
  have hh : infEDist y Uᶜ ≤ infEDist x Uᶜ + edist y x := infEDist_le_infEDist_add_edist
  rw [edist_dist,dist_comm,dist_eq_norm] at hh
  have ha := hh.trans (add_le_add h (ENNReal.ofReal_le_ofReal hd))
  rw [← ENNReal.ofReal_add hδ hδ,← two_mul] at ha
  exact (not_lt_of_ge ha) hy

def radius (L T δ : ℝ) := min T (δ / L^2)

def source (L T δ : ℝ) (U : Set SpatialVector) := box (radius L T δ) (eroded U δ)

theorem source_open (L T δ : ℝ) (U : Set SpatialVector) : IsOpen (source L T δ U) :=
  isOpen_Ioo.prod (eroded_open U δ)

namespace Setting

variable {L T δ s t : ℝ} {U : Set SpatialVector} {g : X → Sym 4}
    {x : SpatialVector} {p : Base} {z : X} (P : Setting L T U g)

include P

theorem radius_pos (hδ : 0 < δ) : 0 < radius L T δ :=
  lt_min P.width (div_pos hδ (sq_pos_of_pos P.positive))

theorem time_bounds (ht : t ∈ Ioo (-(radius L T δ)) (radius L T δ)) :
    t ∈ Ioo (-T) T ∧ L^2 * |t| < δ := by
  have h := lt_min_iff.mp (abs_lt.mpr ht : |t| < min T (δ / L^2))
  exact ⟨abs_lt.mp h.1,by rw [mul_comm]; exact (lt_div_iff₀ (sq_pos_of_pos P.positive)).mp h.2⟩

theorem zero : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_neg_of_pos P.width,P.width⟩

theorem regular_W : Parabolic.SpatialRegular ⊤ (box T U) (W g) :=
  spatialRegular_of_smooth P.open_box P.smooth_W

theorem displacement (ht : t ∈ flowTime (box T U) (W g) s x) :
    ‖flow (box T U) (W g) (t,s,x) - x‖ ≤ L^2 * |t-s| := by
  have ha := initial_mem ht
  have h := flow_solution P.open_box P.regular_W le_top ha
  obtain ⟨hs,he⟩ := flow_initial P.open_box P.regular_W le_top ha
  have hb := h.interval.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r => W g (r,trajectory (box T U) (W g) s x r)) h.hasDerivWithinAt
    (fun r hr => P.W_speed (h.graph r hr)) hs ht
  rw [he,Real.norm_eq_abs] at hb
  exact hb

/-- A compact spatial bound up to the requested endpoint suffices
for existence there, independently of the direction of time. -/
theorem reaches (hs : s ∈ Ioo (-T) T) (ht : t ∈ Ioo (-T) T)
    (hx : x ∈ eroded U δ) (hd : L^2 * |t-s| ≤ δ) :
    t ∈ flowTime (box T U) (W g) s x := by
  let I := flowTime (box T U) (W g) s x
  let J := uIcc s t ∩ I
  have ha : (s,x) ∈ box T U := ⟨hs,eroded_subset U δ hx⟩
  have h := flow_solution P.open_box P.regular_W le_top ha
  obtain ⟨hs',he⟩ := flow_initial P.open_box P.regular_W le_top ha
  have hsJ : s ∈ J := ⟨left_mem_uIcc,hs'⟩
  have hJ : Solution (box T U) (W g) J (trajectory (box T U) (W g) s x) :=
    h.restrict inter_subset_right ⟨s,hsJ⟩ (ordConnected_Icc.inter h.interval)
  have hc : IsClosed J := by
    apply isClosed_of_closure_subset
    intro r hr
    have hr' := closure_minimal (show J ⊆ uIcc s t from inter_subset_left) isClosed_Icc hr
    refine ⟨hr',Calculus.ClosedFlow.extend_endpoint P.open_box P.regular_W hJ hsJ he hr
      (isCompact_closedBall x δ) (fun _ hy => ⟨ordConnected_Ioo.uIcc_subset hs ht hr',
        eroded_ball hx hy⟩) ?_⟩
    intro u hu
    have hm : |u-s| ≤ |t-s| := by
      simpa only [Real.dist_eq,abs_sub_comm s] using Real.dist_left_le_of_mem_uIcc hu.1
    rw [mem_closedBall,dist_eq_norm]
    exact (P.displacement hu.2).trans ((mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans hd)
  have ho : IsOpen I := isOpen_flowTime P.open_box P.regular_W le_top s x
  have step (r) (_hr : r ∈ uIcc s t) :
      ∀ᶠ u in 𝓝[uIcc s t] r, (r ∈ J → u ∈ J) ∧ (u ∈ J → r ∈ J) := by
    by_cases hJ' : r ∈ J
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hJ'.2)]
        with u hu hi
      exact ⟨fun _ => ⟨hu,hi⟩,fun _ => hJ'⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hJ')] with u hu
      exact ⟨fun hh => False.elim (hJ' hh),fun h' => False.elim (hu h')⟩
  exact (isPreconnected_uIcc.induction₂' (fun r u => r ∈ J → u ∈ J)
    step (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) left_mem_uIcc right_mem_uIcc hsJ).2

theorem forward (hp : p ∈ source L T δ U) :
    p.1 ∈ flowTime (box T U) (W g) 0 p.2 := by
  obtain ⟨ht,hd⟩ := P.time_bounds hp.1
  exact P.reaches P.zero ht hp.2 (by rw [sub_zero]; exact hd.le)

theorem backward (ht : t ∈ Ioo (-(radius L T δ)) (radius L T δ))
    (hx : x ∈ eroded U (2*δ)) : 0 ∈ flowTime (box T U) (W g) t x := by
  obtain ⟨ht',hd⟩ := P.time_bounds ht
  refine P.reaches ht' P.zero hx ?_
  rw [zero_sub,abs_neg]
  linarith [mul_nonneg (sq_nonneg L) (abs_nonneg t)]

end Setting
end Curvature.Einstein.NormalFlow
