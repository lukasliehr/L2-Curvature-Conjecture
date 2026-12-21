import Curvature.Parabolic.Cutoffs.Jets

/-!
# Cutoffs on nested planar balls and time intervals

Lemma `st:fm023-3:cutoffs`. Both constructions use the same numerical
sequence for the bounds, chosen independently of all centers, times
and radii. Spatial derivatives can be read in any coordinate order.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Cutoffs
open Sobolev (directional axis MultiIndex coordinateDirections)
open Real (smoothTransition)

private theorem time_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, ‖deriv smoothTransition t‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smooth_transition.1.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 B,le_max_left _ _,fun t => ?_⟩
  have hn : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  rcases lt_or_ge t 0 with ht|ht
  · have he : smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      (gt_mem_nhds ht).mono fun _ h => smoothTransition.zero_of_nonpos h.le
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact hn
  rcases le_or_gt t 1 with h|h
  · exact (hB _ ⟨ht,h⟩).trans (le_max_right _ _)
  have he : smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
    (lt_mem_nhds h).mono fun _ h => smoothTransition.one_of_one_le h.le
  rw [he.deriv_eq,deriv_const,norm_zero]
  exact hn

def constant (k : ℕ) := max (numerical_bounds k).choose time_bound.choose

theorem one_le (k : ℕ) : 1 ≤ constant k :=
  (numerical_bounds k).choose_spec.1.trans (le_max_left _ _)

variable {a b : ℝ}

theorem ordered (c : Plane) (ha : 0 < a) (hab : a < b) (w : List (Fin 2)) (x : Plane) :
    ‖directional (w.map axis) (spatial c a b) x‖ ≤
      constant w.length * ((b-a)⁻¹)^w.length := by
  have h := (numerical_bounds w.length).choose_spec.2 c a b ha hab w.get x
  rw [List.ofFn_get] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
    have := sub_pos.mpr hab
    positivity))

theorem spatial_bound (c : Plane) (ha : 0 < a) (hab : a < b) (ν : MultiIndex 2) (x : Plane) :
    ‖directional (coordinateDirections ν) (spatial c a b) x‖ ≤
      constant (∑ i, ν i) * ((b-a)⁻¹)^(∑ i, ν i) := by
  have h := ordered c ha hab (Mixed.word ν) x
  have he := (Sobolev.coordinateDirections_perm (Mixed.word ν)).length_eq
  rw [List.length_map,Mixed.multiplicity_word,Sobolev.coordinateDirections_length] at he
  rw [← Mixed.derivs_axis]
  simpa only [he,Mixed.derivs] using h

def temporal (a b t : ℝ) := smoothTransition ((t-a)/(b-a))

theorem temporal_smooth (a b : ℝ) : ContDiff ℝ ∞ (temporal a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem temporal_range (a b t : ℝ) : temporal a b t ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem temporal_zero (hab : a < b) {t : ℝ} (ht : t ≤ a) : temporal a b t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_nonneg.mpr hab.le))

theorem temporal_one (hab : a < b) {t : ℝ} (ht : b ≤ t) : temporal a b t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right ht _))

theorem temporal_bound (hab : a < b) (t : ℝ) :
    ‖deriv (temporal a b) t‖ ≤ constant 1 / (b-a) := by
  have h : deriv (temporal a b) t = deriv smoothTransition ((t-a)/(b-a)) * (1/(b-a)) :=
    (((smooth_transition.1.differentiable (by simp)) _).hasDerivAt.comp t
      (((hasDerivAt_id' t).sub_const a).div_const (b-a))).deriv
  rw [h,norm_mul,one_div,Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab.le)),
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((time_bound.choose_spec.2 _).trans (le_max_right _ _))
    (inv_nonneg.mpr (sub_nonneg.mpr hab.le))

theorem spatial_cutoff (c : Plane) (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (spatial c a b) ∧ HasCompactSupport (spatial c a b) ∧
    (∀ x, spatial c a b x ∈ Icc (0:ℝ) 1) ∧ EqOn (spatial c a b) (fun _ => 1) (closedBall c a) ∧
    tsupport (spatial c a b) ⊆ closedBall c b ∧
    ∀ ν : MultiIndex 2, ∀ x, ‖directional (coordinateDirections ν) (spatial c a b) x‖ ≤
      constant (∑ i, ν i) * ((b-a)⁻¹)^(∑ i, ν i) :=
  ⟨spatial_smooth ..,spatial_compact c ha hab,spatial_range c a b,
    fun _ hx => spatial_one ha hab (mem_closedBall_iff_norm.mp hx),
    spatial_support c ha hab,spatial_bound c ha hab⟩

theorem temporal_cutoff (hab : a < b) :
    ContDiff ℝ ∞ (temporal a b) ∧ (∀ t, temporal a b t ∈ Icc (0:ℝ) 1) ∧
    (∀ t ≤ a, temporal a b t = 0) ∧ (∀ t ≥ b, temporal a b t = 1) ∧
    ∀ t, ‖deriv (temporal a b) t‖ ≤ constant 1 / (b-a) :=
  ⟨temporal_smooth ..,temporal_range a b,fun _ => temporal_zero hab,
    fun _ => temporal_one hab,temporal_bound hab⟩

end Curvature.Parabolic.Cutoffs
