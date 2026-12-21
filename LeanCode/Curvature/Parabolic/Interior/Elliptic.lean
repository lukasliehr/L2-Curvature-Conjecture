import Curvature.Parabolic.Interior.Basic

/-!
# Elliptic contractions for array-valued fields

Only the two spatial indices are contracted with the diffusion
matrix. The other slots stay in their Euclidean Hilbert space.
-/

open Filter Metric Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Interior

open Graph (Plane)
open Sobolev (Gradient axis)
open RicciCoordinates (form)
open Curvature.Graph.Tangency (contraction_nonnegative)

variable {A : RicciCoordinates.Mat 2}

theorem Elliptic.semidefinite (h : Elliptic A) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr h.1
  intro u
  let v : Plane := WithLp.toLp 2 u
  rw [star_trivial]
  exact ((show 0 ≤ (1/2:ℝ)*‖v‖^2 by positivity).trans
    (h.2 v).1).trans_eq (Graph.form_dot _ _)

theorem Elliptic.shift (h : Elliptic A) : (A-(1/2:ℝ) • (1:RicciCoordinates.Mat 2)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr (h.1.sub (Matrix.isSymm_one.smul _))
  intro u
  let v : Plane := WithLp.toLp 2 u
  have he : form ((1/2:ℝ) • (1:RicciCoordinates.Mat 2)) v v = (1/2:ℝ)*‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← Graph.form_one,RicciCoordinates.form_apply,
      RicciCoordinates.form_apply]
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [star_trivial]
  refine le_trans (b := form (A-(1/2:ℝ) • 1) v v) ?_ (Graph.form_dot _ _).le
  rw [Graph.form_sub,he]
  exact sub_nonneg.mpr (h.2 _).1

theorem Elliptic.entry (h : Elliptic A) (i j : Fin 2) : |A i j| ≤ 2 := by
  have hi : ‖axis i‖ = 1 := by simp [axis]
  have hj : ‖axis j‖ = 1 := by simp [axis]
  have ha := (h.2 (axis i + axis j)).2
  have hb := (h.2 (axis i - axis j)).2
  have hc := (h.2 (axis i)).1
  have hd := (h.2 (axis j)).1
  have hp := (h.2 (axis i + axis j)).1
  have hm := (h.2 (axis i - axis j)).1
  have hs : form A (axis j) (axis i) = form A (axis i) (axis j) :=
    RicciCoordinates.form_symm h.1 _ _
  simp only [map_add,map_sub,_root_.add_apply,_root_.sub_apply,hs,norm_add_sq_real,
    norm_sub_sq_real,hi,hj] at ha hb hc hd hp hm
  rw [← RicciCoordinates.form_axis A i j]
  change |form A (axis i) (axis j)| ≤ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Elliptic.coercive (h : Elliptic A) (M : Plane →L[ℝ] E) :
    (∑ i : Fin 2, ‖M (axis i)‖^2) ≤
      2 * ∑ i, ∑ j, A i j * ⟪M (axis i),M (axis j)⟫ := by
  let B : Plane →L[ℝ] Plane →L[ℝ] ℝ := ((innerSL ℝ ∘L M).flip ∘L M).flip
  have hb (v w : Plane) : B v w = ⟪M v,M w⟫ := rfl
  have hd := contraction_nonnegative h.shift (B := B) (fun v => by
    rw [hb,real_inner_self_eq_norm_sq]; positivity)
  simp only [hb,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_mul,
    Finset.sum_sub_distrib,Matrix.one_apply] at hd
  norm_num [Fin.sum_univ_two,real_inner_self_eq_norm_sq] at hd ⊢
  linarith

end Curvature.Parabolic.Interior
