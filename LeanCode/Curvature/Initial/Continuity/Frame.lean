import Curvature.Initial.Continuity.Geometry
import Curvature.Initial.Local.Rotation.Basic

/-!
# Orthonormal frame and tangential contraction

Definition 45.1(A3),(A4), `st:initial-cont:setting`. The two
horizontal coordinates of each projected frame vector give a
resolution of the inverse induced metric. This identifies the
ambient trace of an extended form with its tangential trace.
-/

open Matrix Set
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic.Graph
open RicciCoordinates (Mat form form_symm)
open Sobolev (axis sum_coord_axis)

variable {G : Mat 3} {g : Field} {f : Label → ℝ} {w : Label}

theorem frame_pairing (hG : G.PosDef) (u v : Ambient) :
    form G (euclideanOperator (invRoot G) u) (euclideanOperator (invRoot G) v) = ⟪u,v⟫ := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (invRoot_pos hG).isHermitian
  have he : (invRoot G)ᵀ * G * invRoot G = 1 := by
    have hu := (isUnit_iff_ne_zero.mpr (invRoot_pos hG).det_pos.ne')
    have hh : G = (invRoot G)⁻¹ ^ 2 := by rw [Matrix.inv_pow',invRoot_sq hG,Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'))]
    rw [hs.eq]
    conv_lhs => arg 1; arg 2; rw [hh]
    rw [sq,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul,Matrix.nonsing_inv_mul _ hu]
  rw [← Local.form_rotate (invRoot G) (fun _ => G) 0]
  change form ((invRoot G)ᵀ * G * invRoot G) _ _ = _
  rw [he,form_one]

theorem frame_resolution (hG : G.PosDef) (v : Ambient) :
    ∑ i, form G (frame G i) v • frame G i = v := by
  let u := euclideanOperator (invRoot G)⁻¹ v
  have hu : euclideanOperator (invRoot G) u = v := by
    unfold u
    rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (invRoot_pos hG).det_pos.ne'),
      euclideanOperator_one]
  rw [← hu]
  have hh (i : Fin 3) : form G (frame G i) (euclideanOperator (invRoot G) u) = u i := by
    rw [frame,frame_pairing hG,real_inner_comm]
    simp [axis,EuclideanSpace.inner_single_right]
  simp_rw [hh]
  simpa only [frame,map_sum,map_smul] using congrArg (euclideanOperator (invRoot G))
    (sum_coord_axis u)

def projected (g : Field) (f : Label → ℝ) (w : Label) : Ambient →L[ℝ] Plane :=
  horizontal.comp (ContinuousLinearMap.id ℝ Ambient -
    (form (g (Φ f w)) (Parabolic.Graph.normal g f w)).smulRight (Parabolic.Graph.normal g f w))

theorem projected_apply (v : Ambient) : projected g f w v = horizontal (projection g f w v) := rfl

theorem projected_X (hg : ∀ x, (g x).PosDef) (i : Fin 2) :
    projected g f w (X (slope f w) i) = axis i := by
  rw [projected_apply,projection_X g f hg,X,horizontal_point]

theorem conormal_proj (hg : ∀ x, (g x).PosDef) (v : Ambient) :
    ⟪q (slope f w),projection g f w v⟫ = 0 := by
  have hh : form (g (Φ f w)) (Parabolic.Graph.normal g f w) (projection g f w v) = 0 := by
    rw [projection,map_sub,map_smul,smul_eq_mul,Parabolic.Graph.normal,form_N_self (hg _),
      mul_one,sub_self]
  rw [Parabolic.Graph.normal,form_N (hg _)] at hh
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (W_pos (hg _) _).ne')

theorem expand_projection (hg : ∀ x, (g x).PosDef) (v : Ambient) :
    ∑ i, projected g f w v i • X (slope f w) i = projection g f w v := by
  have hh := conormal_proj (f := f) (w := w) hg v
  rw [q_pair,sub_eq_zero] at hh
  rw [lift_sum,lift_apply,projected_apply,← hh,point_split]

theorem projected_form (hg : ∀ x, (g x).PosDef) (v : Ambient) (j : Fin 2) :
    ∑ i, projected g f w v i * metric g f w i j =
      form (g (Φ f w)) v (X (slope f w) j) := by
  have he := congrArg (fun z => form (g (Φ f w)) z (X (slope f w) j))
    (expand_projection (f := f) (w := w) hg v)
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,projection,
    map_sub,_root_.sub_apply,Parabolic.Graph.normal,form_N_X (hg _),mul_zero,sub_zero] at he
  exact he

theorem projected_gram (hg : ∀ x, (g x).PosDef) (i j : Fin 2) :
    ∑ r, projected g f w (frame (g (Φ f w)) r) i * projected g f w (frame (g (Φ f w)) r) j =
      (metric g f w)⁻¹ i j := by
  let e := frame (g (Φ f w))
  let p := projected g f w
  let A : Mat 2 := Matrix.of fun i j => ∑ r, p (e r) i * p (e r) j
  have ha : A * metric g f w = 1 := by
    ext i j
    simp only [A,Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    have he := congrArg (fun z => (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) (p z))
      (frame_resolution (hg (Φ f w)) (X (slope f w) j))
    have hj : p (X (slope f w) j) = axis j := projected_X hg j
    simp only [map_sum,map_smul,hj,smul_eq_mul] at he
    simp only [← Finset.mul_sum,p,projected_form hg]
    refine Eq.trans ?_ (he.trans ?_)
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · change axis j i = (1 : Mat 2) i j
      simp [axis,Matrix.one_apply]
  exact congrArg (fun H : Mat 2 => H i j) (Matrix.inv_eq_left_inv ha).symm

end Curvature.Initial.Continuity
