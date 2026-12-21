import Curvature.Calculus.DeterminantComparison
import Curvature.Geometry.ObserverComparison.Vectors
import Curvature.Measure.ChartDensity.Euclidean

/-!
# Density and differentials on a comparable slice

Part 6, Lemma 32.23 (`st:fd034-2:slice-norms`). Both bounds are
pointwise. The covector estimate uses the dual of the coordinate
metric and the Euclidean operator norm. In a parametrization these
are related to the actual induced volume and the intrinsic covector.
-/

open Matrix Metric Set
open scoped Manifold Real
noncomputable section

namespace Curvature.Registration

open Chart
local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {B : Form X} {H : ℝ}

theorem slice_norms_at (hs : ∀ u v, B u v = B v u) (hH : 1 ≤ H)
    (hc : ∀ v, H⁻¹ * ‖v‖ ^ 2 ≤ B v v ∧ B v v ≤ H * ‖v‖ ^ 2) :
    metricDensity b₃ B ∈ Icc (H ^ (-(3:ℝ)/2)) (H ^ (3/2:ℝ)) ∧
    ∀ α : X →L[ℝ] ℝ, ‖α‖ ≤ √H * √(α (B.inverse α)) := by
  have hp := zero_lt_one.trans_le hH
  have hpos (v : X) (hv : v ≠ 0) : 0 < B v v :=
    (mul_pos (inv_pos.mpr hp) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hc v).1
  constructor
  · let b := (b₃).toBasis
    have hg : (gram B b).IsSymm := IsSymm.ext fun _ _ => hs _ _
    rw [metricDensity_of_positive _ hs hpos]
    refine (DeterminantComparison.bounds hg hH ?_).2.2
    intro v
    have he : b.equivFun.symm v.ofLp = v := by
      apply b.equivFun.symm_apply_eq.mpr
      ext i
      simp [b]
    rw [gram,LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    change _ ≤ B (b.equivFun.symm v.ofLp) (b.equivFun.symm v.ofLp) ∧
      B (b.equivFun.symm v.ofLp) (b.equivFun.symm v.ofLp) ≤ _
    rw [he]
    exact hc v
  · have hi : B.IsInvertible := by
      apply Form.invertible_of_injective
      intro u v huv
      by_contra h
      have hh := hpos _ (sub_ne_zero.mpr h)
      rw [map_sub B,huv,sub_self,_root_.zero_apply] at hh
      exact lt_irrefl _ hh
    obtain ⟨b,hb⟩ := exists_ortho_frame (B := B.toBilinForm) hs hpos rfl
    intro α
    let w := B.inverse α
    have hw : B w = α := hi.self_apply_inverse α
    have hw' : 0 ≤ α w := (hw ▸ (hc w).1 : H⁻¹ * ‖w‖ ^ 2 ≤ α w) |>.trans'
      (mul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg _))
    apply α.opNorm_le_bound (by positivity)
    intro v
    have h : B w v ^ 2 ≤ B w w * B v v := hb.cauchy w v
    rw [hw] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hw']
    exact h.trans ((mul_le_mul_of_nonneg_left (hc v).2 hw').trans_eq (by ring))

/-- The slice in its own coordinates. No continuation of the metric or
the function across the sphere is needed. -/
theorem slice_norms {r : ℝ} {g : X → Form X} (hg : IsMetricOn g (ball 0 r)) (hH : 1 ≤ H)
    (hc : ∀ y ∈ ball 0 r, ∀ v, H⁻¹ * ‖v‖ ^ 2 ≤ g y v v ∧ g y v v ≤ H * ‖v‖ ^ 2)
    (u : X → ℝ) {x : X} (hx : x ∈ ball 0 r) :
    metricDensity b₃ (g x) ∈ Icc (H ^ (-(3:ℝ)/2)) (H ^ (3/2:ℝ)) ∧
    ‖fderiv ℝ u x‖ ≤ √H * √(fderiv ℝ u x ((g x).inverse (fderiv ℝ u x))) :=
  let h := slice_norms_at (hg.symm x hx) hH (hc x hx)
  ⟨h.1,h.2 _⟩

theorem slice_chart_norms {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) 1 M]
    {g : BilinearField 𝓘(ℝ,X) M} (hg : IsRiemannian 𝓘(ℝ,X) g)
    (P : MetricCoordinates 𝓘(ℝ,X) M) {x : X} (hx : x ∈ P.source) (hH : 1 ≤ H)
    (hc : ∀ v, H⁻¹ * ‖v‖ ^ 2 ≤ P.form g x v v ∧ P.form g x v v ≤ H * ‖v‖ ^ 2) :
    P.density b₃ g x ∈ Icc (H ^ (-(3:ℝ)/2)) (H ^ (3/2:ℝ)) ∧
    ∀ α : TangentSpace 𝓘(ℝ,X) (P.toFun x) →L[ℝ] ℝ,
      ‖α.comp (P.paramD x)‖ ≤ √H * √(α ((g (P.toFun x)).inverse α)) := by
  have h := slice_norms_at (B := P.form g x) (fun _ _ => hg.symm _ _ _) hH hc
  refine ⟨h.1,fun α => ?_⟩
  let β := α.comp (P.paramD x)
  obtain ⟨v,hv⟩ := P.paramD_surjective hx ((g (P.toFun x)).inverse α)
  have he : P.form g x v = β := by
    ext w
    rw [P.form_apply,hv,(hg.invertible _).self_apply_inverse]
    rfl
  have hi : (P.form g x).inverse β = v := by
    rw [← he,(P.form_invertible hg.toSmoothMetric hx).inverse_apply_self]
  have hβ := h.2 β
  rw [hi,show β v = α (P.paramD x v) from rfl,hv] at hβ
  exact hβ

end Curvature.Registration
