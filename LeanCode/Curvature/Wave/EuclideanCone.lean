import Curvature.Wave.EuclideanCone.Regular
import Curvature.Wave.FinitePropagation

/-!
# Euclidean solutions in shrinking cones

Part (2) of `st:a3-linear-wave:euclidean` and the support and uniqueness
claims of `st:wave:euclidean-smooth`. The pointwise cone argument applies
to C¹ solutions on the whole slab, with no decay or support hypothesis
on a competing solution. Only the data and the source are compared
almost everywhere on the open spatial sections.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff
noncomputable section

namespace Curvature.Wave.System.Bounded

variable {d q : ℕ} {S : System d q} {T lam Λ R r₀ : ℝ} {x₀ : Eucl d}
    {U V F G : Point d → Eucl q} (h : S.Bounded T lam Λ)

include h

theorem speed_nonneg : 0 ≤ S.speed T lam :=
  (h.speed_bound (p := (0,0)) (show (0:ℝ) ∈ Icc 0 T from left_mem_Icc.mpr h.time.le)).1

theorem cone_pointwise (hR : 0 < R)
    (hF : ContinuousOn F (slab T)) (hU : Regular T (slab T) U) (hu : S.Solves T (slab T) U F)
    (hG : ContinuousOn G (slab T)) (hV : Regular T (slab T) V) (hv : S.Solves T (slab T) V G)
    (hf : ∀ t ∈ Icc 0 T, 0 < R - S.speed T lam * t →
      (fun x => F (t,x)) =ᵐ[volume.restrict (ball x₀ (R - S.speed T lam * t))] fun x => G (t,x))
    (h₀ : (fun x => U (0,x)) =ᵐ[volume.restrict (ball x₀ R)] fun x => V (0,x)) :
    EqOn U V (cone T R (S.speed T lam) x₀) := by
  refine cone_unique h.regularOn hR h.speed_nonneg (fun _ hp => hp.1) h.positive h.order
    (fun p hp => h.coercive p hp.1) (fun _ hp => h.speed_bound hp.1)
    hF hU hu hG hV hv ?_ ?_
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hm : x ∈ ball x₀ (R - S.speed T lam * t) := by
      rwa [mem_ball,dist_eq_norm]
    exact Measure.eqOn_open_of_ae_eq (hf t ht (pos_of_mem_ball hm)) isOpen_ball
      (slab_slice_continuous hF ht).continuousOn (slab_slice_continuous hG ht).continuousOn hm
  · have ht : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr h.time.le
    exact fun _ hx => Measure.eqOn_open_of_ae_eq h₀ isOpen_ball
      (slab_slice_continuous hU.cont ht).continuousOn (slab_slice_continuous hV.cont ht).continuousOn hx

theorem cone_ae (hR : 0 < R)
    (hF : ContinuousOn F (slab T)) (hU : Regular T (slab T) U) (hu : S.Solves T (slab T) U F)
    (hG : ContinuousOn G (slab T)) (hV : Regular T (slab T) V) (hv : S.Solves T (slab T) V G)
    (hf : ∀ t ∈ Icc 0 T, 0 < R - S.speed T lam * t →
      (fun x => F (t,x)) =ᵐ[volume.restrict (ball x₀ (R - S.speed T lam * t))] fun x => G (t,x))
    (h₀ : (fun x => U (0,x)) =ᵐ[volume.restrict (ball x₀ R)] fun x => V (0,x)) :
    ∀ t ∈ Icc 0 T, (fun x => U (t,x)) =ᵐ[volume.restrict (ball x₀ (R - S.speed T lam * t))]
      fun x => V (t,x) := by
  have he := h.cone_pointwise hR hF hU hu hG hV hv hf h₀
  intro t ht
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact he (show (t,x) ∈ cone T R (S.speed T lam) x₀ from
    ⟨ht,by rwa [mem_ball,dist_eq_norm] at hx⟩)

private theorem comparison_radius {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < S.speed T lam * T + 1 - S.speed T lam * t := by
  linarith only [mul_le_mul_of_nonneg_left ht.2 h.speed_nonneg]

private theorem centered {t : ℝ} (ht : t ∈ Icc 0 T) (x : Eucl d) :
    (t,x) ∈ cone T (S.speed T lam * T + 1) (S.speed T lam) x :=
  ⟨ht,by simpa only [sub_self,norm_zero] using h.comparison_radius ht⟩

theorem compact_support (hF : ContinuousOn F (slab T)) (hU : Regular T (slab T) U)
    (hu : S.Solves T (slab T) U F)
    (hf : ∀ t ∈ Icc 0 T, ∀ x, r₀ ≤ ‖x‖ → F (t,x) = 0)
    (h₀ : ∀ x, r₀ ≤ ‖x‖ → U (0,x) = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, r₀ + S.speed T lam * T + 1 ≤ ‖x‖ → U (t,x) = 0 := by
  intro t ht x hx
  let R := S.speed T lam * T + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (mul_nonneg h.speed_nonneg h.time.le) one_pos
  have he (y : Eucl d) (hy : ‖y - x‖ < R) : r₀ ≤ ‖y‖ := by
    have hn := norm_sub_norm_le x y
    rw [norm_sub_rev] at hn
    unfold R at hy
    linarith
  refine cone_vanishes h.regularOn hR h.speed_nonneg
    (show closedCone T R (S.speed T lam) x ⊆ slab T from fun _ hp => hp.1) h.positive h.order
    (fun p hp => h.coercive p hp.1) (fun _ hp => h.speed_bound hp.1)
    hF hU hu ?_ ?_ (t,x) (h.centered ht x)
  · rintro ⟨r,y⟩ ⟨hr,hy⟩
    exact hf r hr y (he y (hy.trans_le
      (sub_le_self R (mul_nonneg h.speed_nonneg hr.1))))
  · intro y hy
    rw [mem_ball,dist_eq_norm] at hy
    exact h₀ y (he y hy)

theorem unique_regular (hF : ContinuousOn F (slab T))
    (hU : Regular T (slab T) U) (hu : S.Solves T (slab T) U F)
    (hV : Regular T (slab T) V) (hv : S.Solves T (slab T) V F)
    (h₀ : ∀ x, U (0,x) = V (0,x)) : EqOn U V (slab T) := by
  rintro ⟨t,x⟩ ht
  have hR : 0 < S.speed T lam * T + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg h.speed_nonneg h.time.le) one_pos
  exact cone_unique h.regularOn hR h.speed_nonneg
    (fun _ hp => hp.1) h.positive h.order (fun p hp => h.coercive p hp.1)
    (fun _ hp => h.speed_bound hp.1) hF hU hu hF hV hv (fun _ _ => rfl)
    (fun y _ => h₀ y) (h.centered ht x)

theorem unique_c1 (hF : ContinuousOn F (slab T))
    (hU : ContDiffOn ℝ 1 U (slab T)) (hu : S.Solves T (slab T) U F)
    (hV : ContDiffOn ℝ 1 V (slab T)) (hv : S.Solves T (slab T) V F)
    (h₀ : ∀ x, U (0,x) = V (0,x)) : EqOn U V (slab T) :=
  h.unique_regular hF (Regular.of_contDiffOn h.time hU) hu (Regular.of_contDiffOn h.time hV) hv h₀

end Curvature.Wave.System.Bounded
