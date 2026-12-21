import Curvature.Initial.ForcedStrip.Geometry.Pairing
import Curvature.Initial.ForcedStrip.Phase.Derivative

/-!
# An orthonormal basis for the leaf trace

For `st:initial-angular:setting` (S3), first normalize the two
coordinate columns by the positive inverse square root of the
pullback metric. The resulting vectors are orthonormal for the
ambient metric and span the image of the chart differential.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Phase
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane form_inner)
open RicciCoordinates (form form_symm Mat)
open Sobolev (axis sum_coord_axis)
open Continuity (times box)

open scoped MatrixOrder in
theorem orthogonalizer_spec {A : Mat 2} (hA : A.PosDef) :
    (orthogonalizer A).PosDef ∧ orthogonalizer A ^ 2 = A⁻¹ := by
  have hn : (orthogonalizer A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)
  have he : orthogonalizer A ^ 2 = A⁻¹ := CFC.sq_sqrt A⁻¹ hA.inv.posSemidef.nonneg
  refine ⟨hn.posDef_iff_isUnit.mpr ?_,he⟩
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro hz
  have hh := hA.inv.det_pos
  rw [← he,Matrix.det_pow,hz] at hh
  norm_num at hh

theorem orthogonalizer_pair {A : Mat 2} (hA : A.PosDef) (u v : Plane) :
    form A (euclideanOperator (orthogonalizer A) u) (euclideanOperator (orthogonalizer A) v) =
      ⟪u,v⟫ := by
  obtain ⟨hp,hs⟩ := orthogonalizer_spec hA
  have hu := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have he : orthogonalizer A * A * orthogonalizer A = 1 := by
    have hh : A = (orthogonalizer A)⁻¹ ^ 2 := by
      rw [Matrix.inv_pow',hs,Matrix.inv_eq_left_inv
        (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))]
    conv_lhs => arg 1; arg 2; rw [hh]
    rw [sq,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul,Matrix.nonsing_inv_mul _ hu]
  rw [form_inner,real_inner_comm,← form_inner,
    form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian),form_inner,← euclideanOperator_mul,
    ← euclideanOperator_mul]
  rw [he,euclideanOperator_one]

variable (F : Phase) {g : Field} (hg : ∀ x, (g x).PosDef) (w : Sphere)
    {x : Ambient} {s : ℝ} {y : Plane}

theorem push_pair (g : Field) (hs : s ∈ times 2) (y u v : Plane) :
    form (g (F.X w (s,y))) (F.push w s y u) (F.push w s y v) =
      form (F.gamma g w s y) u v :=
  (EntireGraph.pullback (F.slice w hs) (F.Q w) g y u v).symm

theorem push_du (h : S2 F) (hs : s ∈ times 2) (y v : Plane) :
    F.du w (F.X w (s,y)) (F.push w s y v) = 0 := by
  have hm : MapsTo (fun z => F.X w (s,z)) univ (F.S w) := fun _ hz => F.mem w ⟨hs,hz⟩
  have h₁ := ((h.smooth_u w).differentiableOn (by simp) _ (F.mem w
    (show (s,y) ∈ box 2 from ⟨hs,trivial⟩))).hasFDerivWithinAt
  have h₂ := ((F.chart w hs).1.differentiable (by simp) y).hasFDerivAt
  have h₃ := h₁.comp_hasFDerivAt y h₂ (.of_forall fun z => hm (mem_univ z))
  have he : (fun x => F.u (x,w)) ∘ (fun z => F.X w (s,z)) = fun _ => s :=
    funext fun z => F.u_X w (z := (s,z)) ⟨hs,trivial⟩
  rw [he] at h₃
  exact (DFunLike.congr_fun h₃.fderiv.symm v).trans (by simp)

theorem frame_du (g : Field) (h : S2 F) (hx : x ∈ F.S w) (i : Fin 2) :
    F.du w x (F.leafFrame g w x i) = 0 := by
  obtain ⟨⟨s,y⟩,hz,rfl⟩ := hx
  rw [leafFrame,F.u_X w hz,F.foot_X]
  exact F.push_du w h hz.1 _ _

include hg

theorem frame_pair (hx : x ∈ F.S w) (i j : Fin 2) :
    form (g x) (F.leafFrame g w x i) (F.leafFrame g w x j) = if i = j then 1 else 0 := by
  obtain ⟨⟨s,y⟩,hz,rfl⟩ := hx
  have hp := EntireGraph.induced_pos (F.orthogonal w) hg (fun z => F.f w (s,z)) y
  rw [leafFrame,leafFrame,F.u_X w hz,F.foot_X,F.push_pair w g hz.1,orthogonalizer_pair hp]
  simp [axis,EuclideanSpace.inner_single_right,eq_comm]

theorem frame_spans (hs : s ∈ times 2) (y v : Plane) :
    ∃ c : Plane, F.push w s y v = ∑ i, c i • F.leafFrame g w (F.X w (s,y)) i := by
  let Q := orthogonalizer (F.gamma g w s y)
  have hp : Q.PosDef := (orthogonalizer_spec
    (EntireGraph.induced_pos (F.orthogonal w) hg (fun z => F.f w (s,z)) y)).1
  let c := euclideanOperator Q⁻¹ v
  have he : euclideanOperator Q c = v := by
    unfold c
    rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
      euclideanOperator_one]
  refine ⟨c,?_⟩
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  simp only [leafFrame,F.u_X w hz,F.foot_X]
  have hh := congrArg (F.push w s y) ((congrArg (euclideanOperator Q) (sum_coord_axis c)).trans he)
  simpa only [map_sum,map_smul] using hh.symm

end Curvature.Initial.ForcedStrip.Phase
