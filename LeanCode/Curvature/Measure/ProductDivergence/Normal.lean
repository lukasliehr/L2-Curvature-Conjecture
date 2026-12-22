import Curvature.Geometry.ManifoldMetric
import Curvature.Measure.ProductDivergence.Density
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Unit normals and induced area on a product

For `st:fm109-2:divergence-curvature`, on the faces of a product with the
first coordinate `w`. The unit normals are the two normalized gradients of
`w`. The cofactor formula turns the flux against the induced area into the
first component of the field times the full coordinate density.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.ProductDivergence

open Chart (Form Lin gram gram_apply rootDet)
open Sobolev (axis)

variable {d : ℕ}

abbrev Plane (d : ℕ) := Sobolev.Domain d
abbrev Base (d : ℕ) := ℝ × Plane d

/-- The standard basis of the plane. -/
def planar (d : ℕ) : Basis (Fin d) ℝ (Plane d) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

theorem planar_apply (i : Fin d) : planar d i = axis i := by simp [planar,axis]

theorem planar_repr (v : Plane d) (i : Fin d) : (planar d).repr v i = v i := by
  rw [planar,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]

/-- The standard basis of the product, with the normal coordinate first. -/
def full (d : ℕ) : Basis (Fin (d+1)) ℝ (Base d) :=
  Basis.ofEquivFun (((LinearEquiv.refl ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))).trans
    (Fin.consLinearEquiv ℝ fun _ : Fin (d+1) => ℝ))

theorem full_repr (z : Base d) (i : Fin (d+1)) :
    (full d).repr z i = (Fin.cons z.1 z.2 : Fin (d+1) → ℝ) i := by
  rw [← Basis.equivFun_apply,full,Basis.equivFun_ofEquivFun]
  rfl

theorem full_zero : full d 0 = (1,0) := by
  refine (full d).repr.injective (Finsupp.ext fun i => ?_)
  rw [Basis.repr_self,full_repr]
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem full_succ (i : Fin d) : full d i.succ = (0,axis i) := by
  refine (full d).repr.injective (Finsupp.ext fun j => ?_)
  rw [Basis.repr_self,full_repr]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [axis,Finsupp.single_apply,Pi.single_apply,eq_comm]

/-- The metric induced on a slice of the first coordinate. -/
def induced (B : Form (Base d)) : Form (Plane d) :=
  pullForm (ContinuousLinearMap.inr ℝ ℝ (Plane d)) B

theorem induced_apply (B : Form (Base d)) (v w : Plane d) : induced B v w = B (0,v) (0,w) := rfl

/-- Unit length and orthogonality to the slice, with no choice of a side. -/
structure IsUnitNormal (B : Form (Base d)) (ν : Base d) : Prop where
  unit : B ν ν = 1
  tangent : ∀ v : Plane d, B ν (0,v) = 0

/-- The normalized gradient of the first coordinate. -/
def normal (B : Form (Base d)) : Base d :=
  let V := B.inverse (ContinuousLinearMap.fst ℝ ℝ (Plane d))
  (√V.1)⁻¹ • V

namespace IsUnitNormal

variable {B : Form (Base d)} {ν : Base d}

theorem pair (hν : IsUnitNormal B ν) (V : Base d) : B ν V = V.1 * B ν (1,0) := by
  have hv : V = V.1 • ((1:ℝ),(0:Plane d)) + (0,V.2) := by ext <;> simp
  conv_lhs => rw [hv,map_add,map_smul,hν.tangent,add_zero,smul_eq_mul]

theorem inverse_height (hν : IsUnitNormal B ν) : ν.1 * B ν (1,0) = 1 :=
  (hν.pair ν).symm.trans hν.unit

theorem height_pos (hν : IsUnitNormal B ν) (hp : 0 < ν.1) : 0 < B ν (1,0) :=
  pos_of_mul_pos_right (by rw [hν.inverse_height]; exact one_pos) hp.le

theorem neg (hν : IsUnitNormal B ν) : IsUnitNormal B (-ν) :=
  ⟨by simpa using hν.unit,fun v => by simpa using hν.tangent v⟩

/-- The cofactor formula for the slice, through the normal. -/
theorem cofactor (hν : IsUnitNormal B ν) (hs : ∀ v w, B v w = B w v) :
    (gram B (full d)).det = B ν (1,0) ^ 2 * (gram (induced B) (planar d)).det := by
  let G := gram B (full d)
  let n : Fin (d+1) → ℝ := fun i => (full d).repr ν i
  let c := B ν (1,0)
  have hG : G *ᵥ n = Pi.single 0 c := by
    funext i
    have h : (G *ᵥ n) i = B ν (full d i) := by
      rw [hs]
      conv_rhs => rw [← (full d).sum_repr ν]
      simp only [map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,G,n,gram_apply,mul_comm]
    rw [h]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [full_zero,Pi.single_eq_same]
    · rw [full_succ,hν.tangent,Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
  have hm : G.submatrix Fin.succ Fin.succ = gram (induced B) (planar d) := by
    ext i j
    change gram B (full d) i.succ j.succ = _
    rw [gram_apply,gram_apply,full_succ,full_succ,induced_apply,planar_apply,planar_apply]
  have h := congrFun (congrArg (G.adjugate *ᵥ ·) hG) 0
  simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul,Matrix.mulVec_single,Matrix.col_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix,Fin.val_zero,add_zero,pow_zero,one_mul,
    Fin.succAbove_zero,op_smul_eq_mul,hm] at h
  have hn : n 0 = ν.1 := full_repr ν 0
  have hc : ν.1 * c = 1 := hν.inverse_height
  rw [hn] at h
  change G.det = c^2 * _
  linear_combination c * h - G.det * hc

/-- The outward flux density on the upper face. -/
theorem flux_upper (hν : IsUnitNormal B ν) (hs : ∀ v w, B v w = B w v) (hp : 0 < ν.1)
    (V : Base d) : B V ν * rootDet (planar d) (induced B) = V.1 * rootDet (full d) B := by
  have hc := hν.height_pos hp
  rw [hs,hν.pair,rootDet,rootDet,hν.cofactor hs,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc.le,mul_assoc]

/-- The outward flux density on the lower face, with its sign. -/
theorem flux_lower (hν : IsUnitNormal B ν) (hs : ∀ v w, B v w = B w v) (hp : ν.1 < 0)
    (V : Base d) : B V ν * rootDet (planar d) (induced B) = -(V.1 * rootDet (full d) B) := by
  have h := hν.neg.flux_upper hs (neg_pos.mpr hp) V
  rw [map_neg,neg_mul] at h
  rw [← h,neg_neg]

end IsUnitNormal

section Existence

variable {B : Form (Base d)}

private theorem invertible (hp : ∀ v, v ≠ 0 → 0 < B v v) : B.IsInvertible :=
  Form.invertible_of_injective fun u v huv => by_contra fun hne => by
    have h₀ : B (u-v) = 0 := by rw [map_sub,huv,sub_self]
    exact (hp _ (sub_ne_zero.mpr hne)).ne' (DFunLike.congr_fun h₀ (u-v))

/-- On each side of a slice there is exactly one unit normal. -/
theorem normal_spec (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    IsUnitNormal B (normal B) ∧ 0 < (normal B).1 ∧
      ∀ ν, IsUnitNormal B ν → (0 < ν.1 → ν = normal B) ∧ (ν.1 < 0 → ν = -normal B) := by
  let V := B.inverse (ContinuousLinearMap.fst ℝ ℝ (Plane d))
  have hB : ∀ W : Base d, B V W = W.1 := fun W =>
    DFunLike.congr_fun
      ((invertible hp).self_apply_inverse (ContinuousLinearMap.fst ℝ ℝ (Plane d))) W
  have hV : 0 < V.1 := by
    rw [← hB]
    refine hp V fun h₀ => ?_
    have h := hB (1,0)
    rw [h₀,map_zero] at h
    exact zero_ne_one h
  have hr : 0 < √V.1 := Real.sqrt_pos.mpr hV
  have hn : normal B = (√V.1)⁻¹ • V := rfl
  have h₁ : 0 < (normal B).1 := by
    rw [hn]
    exact mul_pos (inv_pos.mpr hr) hV
  have h₀ : IsUnitNormal B (normal B) := by
    refine ⟨?_,fun v => ?_⟩
    · simp only [hn,map_smul,smul_apply,hB,smul_eq_mul]
      rw [← mul_assoc,← mul_inv,Real.mul_self_sqrt hV.le,inv_mul_cancel₀ hV.ne']
    · rw [hn,map_smul,smul_apply,hB,smul_zero]
  have hu : ∀ ν, IsUnitNormal B ν → 0 < ν.1 → ν = normal B := by
    intro ν hν hpos
    have he : ν = B ν (1,0) • V := (invertible hp).injective (ContinuousLinearMap.ext fun W => by
      rw [hν.pair,map_smul,smul_apply,hB,smul_eq_mul,mul_comm])
    have hc := hν.height_pos hpos
    have h₂ : B ν (1,0) ^ 2 * V.1 = 1 := by
      have h := hν.inverse_height
      have h₃ : ν.1 = B ν (1,0) * V.1 := congrArg Prod.fst he
      rw [h₃] at h
      linear_combination h
    have h₄ : B ν (1,0) = (√V.1)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← Real.sqrt_sq hc.le,← Real.sqrt_mul (sq_nonneg _),h₂,Real.sqrt_one]
    rw [hn,← h₄]
    exact he
  exact ⟨h₀,h₁,fun ν hν => ⟨hu ν hν,fun h => neg_eq_iff_eq_neg.mp
    (hu (-ν) hν.neg (neg_pos.mpr h))⟩⟩

end Existence

end Curvature.ProductDivergence
