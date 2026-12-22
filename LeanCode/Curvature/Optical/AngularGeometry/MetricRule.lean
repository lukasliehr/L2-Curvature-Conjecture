import Curvature.Optical.AngularGeometry.TensorEvaluation

/-!
# The connection induced on tensor powers

`st:fm114-1:metric-projection`, tensor powers and the norm derivative. A metric covariant derivative
in one direction is given on the sections of a family of finite-dimensional fibres. The dual rule
and the evaluation rule determine the derivative of a mixed tensor. In a frame the derivatives of
the metric and of its inverse cancel the connection matrices in every slot.
-/

open Module Finset Function Filter
open scoped Matrix Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Tensor

/-- A covariant derivative at x in the direction δ, on the sections of a family of
finite-dimensional fibres, which is compatible with a nondegenerate symmetric form. -/
structure MetricRule {B : Type*} {x : B} (δ : Direction x) (W : B → Type*)
    [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] where
  flat : ∀ y, W y ≃ₗ[ℝ] Dual ℝ (W y)
  symm : ∀ y u w, flat y u w = flat y w u
  has : (∀ y, W y) → W x → Prop
  unique : ∀ {Y : ∀ y, W y} {a b : W x}, has Y a → has Y b → a = b
  congr : ∀ {Y Z : ∀ y, W y} {a : W x}, has Y a → (∀ᶠ y in δ.near, Z y = Y y) → has Z a
  combine : ∀ {ι : Type} [Fintype ι] {f : ι → B → ℝ} {a : ι → ℝ} {e : ι → ∀ y, W y} {e' : ι → W x},
    (∀ i, δ.has (f i) (a i)) → (∀ i, has (e i) (e' i)) →
      has (fun y => ∑ i, f i y • e i y) (∑ i, (a i • e i x + f i x • e' i))
  metric : ∀ {Y Z : ∀ y, W y} {Y' Z' : W x}, has Y Y' → has Z Z' →
    δ.has (fun y => flat y (Y y) (Z y)) (flat x Y' (Z x) + flat x (Y x) Z')
  frame : ∃ (k : ℕ) (e : Fin k → ∀ y, W y) (e' : Fin k → W x), (∀ i, has (e i) (e' i)) ∧
    ∀ᶠ y in δ.near, LinearIndependent ℝ (fun i => e i y) ∧
      ⊤ ≤ Submodule.span ℝ (Set.range fun i => e i y)

variable {B : Type*} {x : B} {δ : Direction x} {W : B → Type*} [∀ y, AddCommGroup (W y)]
    [∀ y, Module ℝ (W y)]

namespace MetricRule

variable (R : MetricRule δ W) {r s : ℕ}

/-- The dual rule `X(l(Y)) = (D_X l)(Y) + l(D_X Y)`. -/
def HasDual (l : ∀ y, Dual ℝ (W y)) (l' : Dual ℝ (W x)) : Prop :=
  ∀ (Y : ∀ y, W y) (Y' : W x), R.has Y Y' → δ.has (fun y => l y (Y y)) (l' (Y x) + l x Y')

/-- The evaluation rule for the derivative `F'` of a tensor section of type `(r,s)`. The derivative
of the evaluation has one term for the tensor and one for every argument. -/
def HasTensor (F : ∀ y, Tensor (W y) r s) (F' : Tensor (W x) r s) : Prop :=
  ∀ (l : Fin r → ∀ y, Dual ℝ (W y)) (l' : Fin r → Dual ℝ (W x)) (Y : Fin s → ∀ y, W y)
    (Y' : Fin s → W x), (∀ i, R.HasDual (l i) (l' i)) → (∀ j, R.has (Y j) (Y' j)) →
      δ.has (fun y => evaluate (fun i => l i y) (fun j => Y j y) (F y))
        (evaluate (fun i => l i x) (fun j => Y j x) F' +
          ∑ i, evaluate (update (fun i => l i x) i (l' i)) (fun j => Y j x) (F x) +
            ∑ j, evaluate (fun i => l i x) (update (fun j => Y j x) j (Y' j)) (F x))

/-- A local frame of differentiable sections. -/
structure Frame (ι : Type) where
  vec : ι → ∀ y, W y
  deriv : ι → W x
  has : ∀ i, R.has (vec i) (deriv i)
  basis : ∀ᶠ y in δ.near, LinearIndependent ℝ (fun i => vec i y) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range fun i => vec i y)

theorem exists_frame : ∃ k : ℕ, Nonempty (R.Frame (Fin k)) := by
  obtain ⟨k,e,e',h,hb⟩ := R.frame
  exact ⟨k,⟨⟨e,e',h,hb⟩⟩⟩

namespace Frame

variable {R} {ι : Type} (e : R.Frame ι)

/-- The basis of a fibre near the point. -/
def at' {y : B} (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) : Basis ι ℝ (W y) := Basis.mk h.1 h.2

theorem at_apply {y : B} (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) (i : ι) : e.at' h i = e.vec i y :=
  Basis.mk_apply h.1 h.2 i

/-- The basis at the point itself. -/
def base : Basis ι ℝ (W x) := e.at' (δ.point e.basis)

theorem base_apply (i : ι) : e.base i = e.vec i x := e.at_apply _ i

/-- The matrix of the metric. -/
def gram (y : B) : Matrix ι ι ℝ := Matrix.of fun i j => R.flat y (e.vec i y) (e.vec j y)

/-- The connection matrix, `D e_j = ∑_i Γ_{ij} e_i`. -/
def Γ : Matrix ι ι ℝ := Matrix.of fun i j => e.base.repr (e.deriv j) i

variable [Fintype ι]

theorem deriv_eq (j : ι) : e.deriv j = ∑ i, e.Γ i j • e.vec i x := by
  conv_lhs => rw [← e.base.sum_repr (e.deriv j)]
  exact sum_congr rfl fun i _ => by rw [e.base_apply]; rfl

theorem gram_var : δ.Var e.gram (e.Γᵀ * e.gram x + e.gram x * e.Γ) := by
  intro i j
  have h := R.metric (e.has i) (e.has j)
  have he : R.flat x (e.deriv i) (e.vec j x) + R.flat x (e.vec i x) (e.deriv j) =
      (e.Γᵀ * e.gram x + e.gram x * e.Γ) i j := by
    rw [e.deriv_eq i,e.deriv_eq j,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact congrArg₂ _ rfl (sum_congr rfl fun k _ => mul_comm _ _)
  rwa [he] at h

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem gram_eq {y : B} (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) :
    e.gram y = Matrix.of fun i j => R.flat y (e.at' h i) (e.at' h j) :=
  Matrix.ext fun i j => by rw [Matrix.of_apply,e.at_apply,e.at_apply]; rfl

theorem gram_inv {y : B} (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) : e.gram y * (e.gram y)⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ ?_
  rw [e.gram_eq h]
  refine Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun i j =>
    (e.at' h).dualBasis i ((R.flat y).symm ((e.at' h).dualBasis j))) ?_
  ext i j
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply]
  rw [evaluation_sum,R.symm,LinearEquiv.apply_symm_apply,Basis.dualBasis_apply_self]

theorem inverse_var : δ.Var (fun y => (e.gram y)⁻¹)
    ((e.gram x)⁻¹ * -e.Γᵀ - e.Γ * (e.gram x)⁻¹) := by
  have hi : ∀ᶠ y in δ.near, e.gram y * (e.gram y)⁻¹ = 1 := e.basis.mono fun _ h => e.gram_inv h
  have hd : (e.gram x).det ≠ 0 := by
    have h := congrArg Matrix.det (δ.point hi)
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  obtain ⟨N,hN⟩ := e.gram_var.inverse hd
  exact Direction.Var.inverse_metric hi e.gram_var hN

/-- The dual frame, `e^i = ∑_j h^{ij} ⟨e_j,·⟩`. -/
def dual (i : ι) (y : B) : Dual ℝ (W y) := ∑ j, (e.gram y)⁻¹ i j • R.flat y (e.vec j y)

theorem dual_eq {y : B} (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) (i : ι) :
    e.dual i y = (e.at' h).dualBasis i := by
  refine (e.at' h).ext fun k => ?_
  rw [Basis.dualBasis_apply_self,e.at_apply,dual]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have hn : (e.gram y)⁻¹ * e.gram y = 1 := mul_eq_one_comm.mp (e.gram_inv h)
  have hm := congrArg (fun A : Matrix ι ι ℝ => A i k) hn
  beta_reduce at hm
  rw [Matrix.mul_apply,Matrix.one_apply] at hm
  exact hm.trans (if_congr eq_comm rfl rfl)

theorem expand {y : B} (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) (u : W y) :
    u = ∑ i, e.dual i y u • e.vec i y := by
  conv_lhs => rw [← (e.at' h).sum_repr u]
  exact sum_congr rfl fun i _ => by rw [e.dual_eq h,e.at_apply,Basis.dualBasis_apply]

/-- The dual frame obeys the dual rule with the negative transposed connection matrix. -/
theorem dual_has (i : ι) : R.HasDual (e.dual i) (-∑ k, e.Γ i k • e.dual k x) := by
  intro Y Y' hY
  have hc (i : ι) : ∃ a, δ.has (fun y => e.dual i y (Y y)) a := by
    refine ⟨_,δ.congr (Direction.sum fun j =>
      Direction.mul (e.inverse_var i j) (R.metric (e.has j) hY)) (.of_forall fun y => ?_)⟩
    simp only [dual,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  choose a ha using hc
  have hx := δ.point e.basis
  have h := R.unique (R.congr (R.combine ha e.has) (e.basis.mono fun y h => e.expand h (Y y))) hY
  have he : e.dual i x Y' = a i + ∑ k, e.Γ i k * e.dual k x (Y x) := by
    rw [← h]
    have hd (k : ι) : e.dual i x (e.vec k x) = if k = i then 1 else 0 := by
      rw [e.dual_eq hx,← e.at_apply hx,Basis.dualBasis_apply_self]
    have hg (k : ι) : e.dual i x (e.deriv k) = e.Γ i k := by
      rw [e.deriv_eq]
      simp [hd]
    simp only [map_sum,map_add,map_smul,smul_eq_mul,hd,hg,sum_add_distrib,mul_ite,mul_one,
      mul_zero,sum_ite_eq',mem_univ,if_true]
    exact congrArg _ (sum_congr rfl fun k _ => mul_comm _ _)
  have hv : (-∑ k, e.Γ i k • e.dual k x) (Y x) + e.dual i x Y' = a i := by
    rw [he,LinearMap.neg_apply,LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,smul_eq_mul]
    ring
  rw [hv]
  exact ha i

end Frame
end MetricRule
end Curvature.Optical.AngularGeometry
