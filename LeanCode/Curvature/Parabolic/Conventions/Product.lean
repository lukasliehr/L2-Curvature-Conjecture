import Curvature.Parabolic.Fourier.Basic
import Curvature.Sobolev.Product

/-!
# Scalar multiplication and the ordered matrix contraction at order four

The continuous representatives identify the bilinear maps, including
their values at every point. The same constant works for both targets.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]
open Sobolev.Product (C244 contraction contraction_apply contraction_le)

def CP : ℝ := max 1 (8 * C244)
theorem CP_one : 1 ≤ CP := le_max_left _ _
theorem CP_pos : 0 < CP := one_pos.trans_le CP_one

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 130000

scoped instance productTargetGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NormedAddCommGroup (Hs.realSpace 4 2 E →L[ℝ] H 4) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Hs.realSpace 4 2 E)
    (F := H 4)

scoped instance productTargetSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NormedSpace ℝ (Hs.realSpace 4 2 E →L[ℝ] H 4) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Hs.realSpace 4 2 E)
    (F := H 4)

scoped instance productGroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NormedAddCommGroup (Hs.realSpace 4 2 E →L[ℝ] Hs.realSpace 4 2 E →L[ℝ] H 4) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Hs.realSpace 4 2 E)
    (F := Hs.realSpace 4 2 E →L[ℝ] H 4)

namespace Product
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "H₄" => Hs.realSpace 4 2
local notation "rep" => Hs.realRepresentative

theorem ext {u v : H₄ ℝ} (he : ∀ x, rep u x = rep v x) : u = v := by
  have hs : ((2:ℕ):ℝ)/2 < 4 := by norm_num
  have h : (0:ℝ) ≤ 4 := by norm_num
  exact Hs.realPhysical_injective h (Lp.ext ((Hs.realRepresentative_ae hs u h).symm.trans
    ((EventuallyEq.of_eq (funext he)).trans (Hs.realRepresentative_ae hs v h))))

theorem add (u v : H₄ E) (x : Domain 2) :
    rep (u+v : H₄ E) x = rep u x + rep v x :=
  DFunLike.congr_fun (map_add
    (Hs.representativeMap (d := 2) (s := 4) (by norm_num)) u v) x

theorem smul (c : ℝ) (u : H₄ E) (x : Domain 2) :
    rep (c • u : H₄ E) x = c • rep u x :=
  DFunLike.congr_fun (map_smul
    (Hs.representativeMap (d := 2) (s := 4) (by norm_num)) c u) x

def bilinear : H₄ E →ₗ[ℝ] H₄ E →ₗ[ℝ] H₄ ℝ where
  toFun f := {
    toFun := contraction f
    map_add' u v := by
      apply ext
      intro x
      rw [add,contraction_apply,add,contraction_apply,contraction_apply,inner_add_right]
    map_smul' c u := by
      apply ext
      intro x
      rw [RingHom.id_apply,smul,contraction_apply,smul,contraction_apply,inner_smul_right,
        smul_eq_mul] }
  map_add' f g := by
    apply LinearMap.ext
    intro u
    change contraction (f+g) u = contraction f u + contraction g u
    exact ext fun x => by
      rw [add,contraction_apply,add,contraction_apply,contraction_apply,inner_add_left]
  map_smul' c f := by
    apply LinearMap.ext
    intro u
    change contraction (c • f) u = c • contraction f u
    exact ext fun x => by
      rw [smul,contraction_apply,smul,contraction_apply,real_inner_smul_left,smul_eq_mul]

theorem bound (f g : H₄ E) : ‖bilinear f g‖ ≤ CP * ‖f‖ * ‖g‖ :=
  (contraction_le f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))

def dot : H₄ E →L[ℝ] H₄ E →L[ℝ] H₄ ℝ := bilinear.mkContinuous₂ CP bound

theorem norm_dot : ‖dot (E := E)‖ ≤ CP :=
  bilinear.mkContinuous₂_norm_le CP_pos.le bound

end Product

def matrixDot : Hs.realSpace 4 2 Mat →L[ℝ] Hs.realSpace 4 2 Mat →L[ℝ] H 4 :=
  Product.dot

def scalarMul : H 4 →L[ℝ] H 4 →L[ℝ] H 4 := Product.dot

theorem matrixDot_norm : ‖matrixDot‖ ≤ CP := Product.norm_dot
theorem scalarMul_norm : ‖scalarMul‖ ≤ CP := Product.norm_dot

theorem matrixDot_apply (f g : Hs.realSpace 4 2 Mat) (x : Domain 2) :
    Hs.realRepresentative (matrixDot f g) x =
      ⟪Hs.realRepresentative f x,Hs.realRepresentative g x⟫_ℝ :=
  contraction_apply f g x

theorem scalarMul_apply (f g : H 4) (x : Domain 2) :
    Hs.realRepresentative (scalarMul f g) x =
      Hs.realRepresentative f x * Hs.realRepresentative g x :=
  (contraction_apply f g x).trans (by rw [Real.inner_apply,mul_comm])

theorem matrixDot_le (f g : Hs.realSpace 4 2 Mat) :
    ‖matrixDot f g‖ ≤ CP * ‖f‖ * ‖g‖ := Product.bound f g

theorem scalarMul_le (f g : H 4) : ‖scalarMul f g‖ ≤ CP * ‖f‖ * ‖g‖ := Product.bound f g

end Curvature.Parabolic
