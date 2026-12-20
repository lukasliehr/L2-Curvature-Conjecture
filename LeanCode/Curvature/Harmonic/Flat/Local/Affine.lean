import Curvature.Harmonic.Flat.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Rigidity of distance-preserving maps on Euclidean balls

First paragraph of `sc:harmonic:flat-development`. The images of three
coordinate increments at the centre, after scaling, give an orthonormal
basis. Distances to their endpoints and to the centre determine every
coordinate of the map in this basis.
-/

open Filter Metric Set
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic.Flat

variable {f : X → X} {s : Set X} {c : X} {r : ℝ}

private theorem DistOn.inner (hf : DistOn f s) (hc : c ∈ s) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) :
    ⟪f x - f c, f y - f c⟫ = ⟪x - c, y - c⟫ := by
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, ← dist_eq_norm, hf x hx c hc, hf y hy c hc, hf x hx y hy]

theorem DistOn.exists_affine (hf : DistOn f (ball c r)) (hr : 0 < r) :
    ∃ A : X ≃ᵃⁱ[ℝ] X, EqOn f A (ball c r) := by
  obtain ⟨η, hη, hηr⟩ := exists_between hr
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let y (i : Fin 3) := η • e i + c
  have hy (i) : y i ∈ ball c r := by
    simpa [y, mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg hη.le] using hηr
  let w (i : Fin 3) := η⁻¹ • (f (y i) - f c)
  have he (i) (z) (hz : z ∈ ball c r) : ⟪w i, f z - f c⟫ = ⟪e i, z - c⟫ := by
    rw [show w i = _ from rfl, real_inner_smul_left, hf.inner (mem_ball_self hr) (hy i) hz]
    rw [show y i - c = η • e i from add_sub_cancel_right _ _, real_inner_smul_left,
      inv_mul_cancel_left₀ hη.ne']
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show w j = η⁻¹ • (f (y j) - f c) from rfl, real_inner_smul_right, he i _ (hy j),
      show y j - c = η • e j from add_sub_cancel_right _ _, real_inner_smul_right,
      inv_mul_cancel_left₀ hη.ne', e.inner_eq_ite]
  let B := OrthonormalBasis.mk hw
    (hw.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm).ge
  let A := ((AffineIsometryEquiv.vaddConst ℝ c).symm.trans
    B.repr.symm.toAffineIsometryEquiv).trans (AffineIsometryEquiv.vaddConst ℝ (f c))
  refine ⟨A, fun z hz => ?_⟩
  have hz' : B.repr (f z - f c) = z - c := by
    apply PiLp.ext
    intro i
    rw [B.repr_apply_apply, show B i = w i by simp [B], he i z hz, ← e.repr_apply_apply]
    exact EuclideanSpace.basisFun_repr _ _ _ _
  change f z = B.repr.symm (z - c) + f c
  rw [← hz', LinearIsometryEquiv.symm_apply_apply, sub_add_cancel]

theorem affine_ext {A B : X ≃ᵃⁱ[ℝ] X} {x : X} (he : (A : X → X) =ᶠ[𝓝 x] B) :
    A = B := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp he
  exact AffineIsometryEquiv.toAffineEquiv_injective
    (AffineEquiv.ext_on (isOpen_ball.affineSpan_eq_top ⟨x, mem_ball_self hr⟩)
      A.toAffineEquiv B.toAffineEquiv fun _ hz => h hz)

theorem DistOn.existsUnique_affine (hf : DistOn f (ball c r)) (hr : 0 < r) :
    ∃! A : X ≃ᵃⁱ[ℝ] X, EqOn f A (ball c r) := by
  obtain ⟨A, hA⟩ := hf.exists_affine hr
  refine ⟨A, hA, fun B hB => affine_ext (x := c) ?_⟩
  filter_upwards [ball_mem_nhds c hr] with y hy using (hB hy).symm.trans (hA hy)

end Curvature.Harmonic.Flat
