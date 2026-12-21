import Curvature.Parabolic.GraphSetting
import Curvature.Angular.Sphere

/-!
# Constant orthogonal changes of the Cartesian graph axes

Definition 44.4 (`st:initial-local:rotations`). Use the matrix convention
x = Q x' and the induced map on both lower slots of a field. The
length and coordinate identities also allow reversed orientation.
-/

open Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Local

open Parabolic.Graph (Field Ambient Plane point form_inner)
open RicciCoordinates (Mat form)
open Sobolev (axis)

variable {Q : Mat 3}

def rotate (Q : Mat 3) (g : Field) (x : Ambient) : Mat 3 :=
  Qᵀ * g (euclideanOperator Q x) * Q

theorem norm_map (hQ : Qᵀ * Q = 1) (x : Ambient) : ‖euclideanOperator Q x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← gram_matrix_form,hQ,matrix_form_inner]
  change ⟪x,euclideanOperator 1 x⟫ = _
  rw [euclideanOperator_one,real_inner_self_eq_norm_sq]

def iso (hQ : Qᵀ * Q = 1) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  let L : Ambient →ₗᵢ[ℝ] Ambient :=
    { (euclideanOperator Q).toLinearMap with norm_map' := norm_map hQ }
  LinearIsometryEquiv.ofSurjective L
    ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp L.injective)

theorem iso_apply (hQ : Qᵀ * Q = 1) (x : Ambient) : iso hQ x = euclideanOperator Q x := rfl

theorem form_rotate (Q : Mat 3) (g : Field) (x u v : Ambient) :
    form (rotate Q g x) u v =
      form (g (euclideanOperator Q x)) (euclideanOperator Q u) (euclideanOperator Q v) := by
  rw [form_inner,form_inner,rotate,euclideanOperator_mul,euclideanOperator_mul,
    real_inner_comm,real_inner_comm _ (euclideanOperator Q u),
    EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,star_trivial]
  let w := euclideanOperator (g (euclideanOperator Q x)) (euclideanOperator Q v)
  change u.ofLp ⬝ᵥ Qᵀ *ᵥ w.ofLp = (Q *ᵥ u.ofLp) ⬝ᵥ w.ofLp
  rw [dotProduct_mulVec,vecMul_transpose]

theorem height_axis (hQ : Qᵀ * Q = 1) {w : Ambient} (he : euclideanOperator Q (axis 2) = w)
    (y : Plane) (z : ℝ) : ⟪euclideanOperator Q (point y z),w⟫ = z := by
  rw [← he,← iso_apply hQ,← iso_apply hQ,LinearIsometryEquiv.inner_map_map]
  simp [axis,EuclideanSpace.inner_single_right]

def conjugate (Q : Mat 3) : Mat 3 →L[ℝ] Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun A := Qᵀ * A * Q
    map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
    map_smul' c A := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }

theorem rotate_smooth (Q : Mat 3) {g : Field} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (rotate Q g) :=
  (conjugate Q).contDiff.comp (hg.comp (euclideanOperator Q).contDiff)

theorem rotate_symm {g : Field} (hs : ∀ x, (g x).IsSymm) (Q : Mat 3) (x : Ambient) :
    (rotate Q g x).IsSymm := by
  rw [Matrix.IsSymm,rotate,transpose_mul,transpose_mul,transpose_transpose,(hs _).eq,Matrix.mul_assoc]

theorem rotate_positive (hQ : Qᵀ * Q = 1) {g : Field} (hp : ∀ x, (g x).PosDef) (x : Ambient) :
    (rotate Q g x).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
    (rotate_symm (fun y => Matrix.isHermitian_iff_isSymm.mp (hp y).isHermitian) Q x),?_⟩
  intro v hv
  let u : Ambient := WithLp.toLp 2 v
  have hn : u ≠ 0 := fun he => hv (congrArg WithLp.ofLp he)
  rw [star_trivial]
  change 0 < u.ofLp ⬝ᵥ (rotate Q g x) *ᵥ u.ofLp
  rw [← Parabolic.Graph.form_dot,form_rotate]
  exact Parabolic.Graph.form_positive (hp _) ((map_ne_zero_iff (iso hQ) (iso hQ).injective).mpr hn)

end Curvature.Initial.Local
