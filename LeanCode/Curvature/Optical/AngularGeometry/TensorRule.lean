import Curvature.Optical.AngularGeometry.MetricRule

/-!
# Existence and metric property of the induced tensor connection

`st:fm114-1:metric-projection`, tensor powers. In a frame the evaluation rule is the coordinate
formula with one connection matrix for every slot. This gives existence and uniqueness of the
derivative of a mixed tensor with differentiable components and the product rule for the metric
pairing.
-/

open Module Finset Function Filter
open scoped Matrix Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Tensor

variable {B : Type*} {x : B} {δ : Direction x} {W : B → Type*} [∀ y, AddCommGroup (W y)]
    [∀ y, Module ℝ (W y)] {R : MetricRule δ W} {r s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace MetricRule

namespace Frame

variable (e : R.Frame ι)

/-- The components of a tensor section in the frame. -/
def array (F : ∀ y, Tensor (W y) r s) (y : B) : Entries ι r s :=
  Matrix.of fun I J => evaluate (fun i => e.dual (I i) y) (fun j => e.vec (J j) y) (F y)

theorem array_eq (F : ∀ y, Tensor (W y) r s) {y : B}
    (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
      ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) :
    e.array F y = arrayOf (e.at' h) (F y) := by
  ext I J
  rw [arrayOf,Matrix.of_apply,components_eq_evaluate]
  refine congrArg₂ (fun u z => evaluate u z (F y)) (funext fun i => ?_) (funext fun j => ?_)
  · exact e.dual_eq h _
  · exact (e.at_apply h _).symm

theorem array_base (F : ∀ y, Tensor (W y) r s) : e.array F x = arrayOf e.base (F x) :=
  e.array_eq F _

/-- The tensor with the components given by the connection formula. -/
def tensor (F : ∀ y, Tensor (W y) r s) (D : Entries ι r s) : Tensor (W x) r s :=
  (components e.base r s).symm fun q => covar e.Γ (e.array F x) D q.1 q.2

theorem arrayOf_tensor (F : ∀ y, Tensor (W y) r s) (D : Entries ι r s) :
    arrayOf e.base (e.tensor F D) = covar e.Γ (e.array F x) D := by
  ext I J
  rw [arrayOf,Matrix.of_apply,tensor,LinearEquiv.apply_symm_apply]

/-- A tensor with a derivative in the sense of the evaluation rule has differentiable components
and the derivative is given by the connection formula. -/
theorem array_var {F : ∀ y, Tensor (W y) r s} {F' : Tensor (W x) r s} (h : R.HasTensor F F') :
    ∃ D : Entries ι r s, δ.Var (e.array F) D ∧ arrayOf e.base F' = covar e.Γ (e.array F x) D := by
  let A' : Entries ι r s := arrayOf e.base F'
  refine ⟨A' - infinitesimal r e.Γ * e.array F x + e.array F x * infinitesimal s e.Γ,?_,?_⟩
  · intro I J
    have hc := h (fun i => e.dual (I i)) (fun i => -∑ k, e.Γ (I i) k • e.dual k x)
      (fun j => e.vec (J j)) (fun j => e.deriv (J j)) (fun i => e.dual_has _) fun j => e.has _
    have h₀ : evaluate (fun i => e.dual (I i) x) (fun j => e.vec (J j) x) F' = A' I J := by
      change _ = components e.base r s F' (I,J)
      rw [components_eq_evaluate]
      refine congrArg₂ (fun u z => evaluate u z F') (funext fun i => ?_) (funext fun j => ?_)
      · exact e.dual_eq _ _
      · exact (e.base_apply _).symm
    have h₁ (i : Fin r) : evaluate (update (fun i => e.dual (I i) x) i
        (-∑ k, e.Γ (I i) k • e.dual k x)) (fun j => e.vec (J j) x) (F x) =
          -∑ k, e.Γ (I i) k * e.array F x (update I i k) J := by
      have hs : -∑ k, e.Γ (I i) k • e.dual k x = ∑ k, (-(e.Γ (I i) k)) • e.dual k x := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun k _ => (neg_smul _ _).symm
      rw [hs,← sum_neg_distrib,evaluate_upper]
      refine sum_congr rfl fun k _ => ?_
      rw [neg_mul,array,Matrix.of_apply]
      refine congrArg (fun u => -(e.Γ (I i) k * evaluate u _ (F x))) (funext fun a => ?_)
      by_cases ha : a = i
      · subst ha
        rw [update_self,update_self]
      · rw [update_of_ne ha,update_of_ne ha]
    have h₂ (j : Fin s) : evaluate (fun i => e.dual (I i) x) (update (fun j => e.vec (J j) x) j
        (e.deriv (J j))) (F x) = ∑ k, e.Γ k (J j) * e.array F x I (update J j k) := by
      rw [e.deriv_eq,evaluate_lower]
      refine sum_congr rfl fun k _ => ?_
      rw [array,Matrix.of_apply]
      refine congrArg (fun z => e.Γ k (J j) * evaluate _ z (F x)) (funext fun a => ?_)
      by_cases ha : a = j
      · subst ha
        rw [update_self,update_self]
      · rw [update_of_ne ha,update_of_ne ha]
    have hv : (A' - infinitesimal r e.Γ * e.array F x + e.array F x * infinitesimal s e.Γ) I J =
        A' I J + ∑ i, -∑ k, e.Γ (I i) k * e.array F x (update I i k) J +
          ∑ j, ∑ k, e.Γ k (J j) * e.array F x I (update J j k) := by
      rw [Matrix.add_apply,Matrix.sub_apply,upper_action,lower_action,sum_neg_distrib,
        sub_eq_add_neg]
    rw [hv]
    simp only [h₀,h₁,h₂] at hc
    exact hc
  · change A' = _
    rw [covar]
    abel

end Frame

/-- The evaluation rule determines the derivative. -/
theorem HasTensor.unique {F : ∀ y, Tensor (W y) r s} {F' F'' : Tensor (W x) r s}
    (h : R.HasTensor F F') (h' : R.HasTensor F F'') : F' = F'' := by
  obtain ⟨k,⟨e⟩⟩ := R.exists_frame
  obtain ⟨D,hD,he⟩ := e.array_var h
  obtain ⟨D',hD',he'⟩ := e.array_var h'
  apply (components e.base r s).injective
  funext q
  have hq := he.trans ((hD.unique hD') ▸ he'.symm)
  exact congrFun (congrFun hq q.1) q.2

/-- The induced connection is metric, `X⟨F,G⟩ = ⟨D_X F,G⟩ + ⟨F,D_X G⟩` for the full contraction
with the metric in the vector slots and the inverse metric in the covector slots. -/
theorem HasTensor.metric {F G : ∀ y, Tensor (W y) r s} {F' G' : Tensor (W x) r s}
    (hF : R.HasTensor F F') (hG : R.HasTensor G G') :
    δ.has (fun y => metricPair (R.flat y) r s (F y) (G y))
      (metricPair (R.flat x) r s F' (G x) + metricPair (R.flat x) r s (F x) G') := by
  obtain ⟨k,⟨e⟩⟩ := R.exists_frame
  obtain ⟨D,hD,he⟩ := e.array_var hF
  obtain ⟨D',hD',he'⟩ := e.array_var hG
  have hx := δ.point e.basis
  have hp {y : B} (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
      ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) (U V : Tensor (W y) r s) :
      metricPair (R.flat y) r s U V =
        contraction (e.gram y) (e.gram y)⁻¹ (arrayOf (e.at' h) U) (arrayOf (e.at' h) V) := by
    rw [metricPair_contraction (e.at' h) _ (R.symm y),e.gram_eq h]
  have hc := δ.congr (contraction_var e.gram_var e.inverse_var hD hD')
    (g := fun y => metricPair (R.flat y) r s (F y) (G y)) (e.basis.mono fun y h => by
      rw [hp h,e.array_eq F h,e.array_eq G h])
  rw [hp hx,hp hx]
  rw [← he,← he',e.array_base,e.array_base] at hc
  exact hc

/-- The norm derivative, `X⟨F,F⟩ = 2⟨D_X F,F⟩`. -/
theorem HasTensor.square {F : ∀ y, Tensor (W y) r s} {F' : Tensor (W x) r s}
    (hF : R.HasTensor F F') : δ.has (fun y => metricPair (R.flat y) r s (F y) (F y))
      (2 * metricPair (R.flat x) r s F' (F x)) := by
  obtain ⟨k,⟨e⟩⟩ := R.exists_frame
  have h := hF.metric hF
  rwa [metricPair_symm e.base _ (R.symm x) (F x),← two_mul] at h

/-- A tensor section with differentiable components in one frame has a derivative in the sense of
the evaluation rule, given by the connection formula. -/
theorem Frame.hasTensor (e : R.Frame ι) {F : ∀ y, Tensor (W y) r s} {D : Entries ι r s}
    (hF : δ.Var (e.array F) D) : R.HasTensor F (e.tensor F D) := by
  intro l l' Y Y' hl hY
  let P (y : B) : Matrix (Fin r) ι ℝ := Matrix.of fun a k => l a y (e.vec k y)
  let Q (y : B) : Matrix ι (Fin s) ℝ := Matrix.of fun k j => e.dual k y (Y j y)
  let P' : Matrix (Fin r) ι ℝ := Matrix.of fun a k => l' a (e.vec k x)
  let Q' : Matrix ι (Fin s) ℝ := Matrix.of fun k j => e.dual k x (Y' j)
  have hP : δ.Var P (P' + P x * e.Γ) := by
    intro a k
    have h := hl a (e.vec k) (e.deriv k) (e.has k)
    have he : l' a (e.vec k x) + l a x (e.deriv k) = (P' + P x * e.Γ) a k := by
      rw [e.deriv_eq,map_sum,Matrix.add_apply,Matrix.mul_apply]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl)
    rwa [he] at h
  have hQ : δ.Var Q (Q' + -(e.Γ * Q x)) := by
    intro k j
    have h := e.dual_has k (Y j) (Y' j) (hY j)
    have he : (-∑ i, e.Γ k i • e.dual i x) (Y j x) + e.dual k x (Y' j) =
        (Q' + -(e.Γ * Q x)) k j := by
      rw [LinearMap.neg_apply,LinearMap.sum_apply,Matrix.add_apply,Matrix.neg_apply,
        Matrix.mul_apply,add_comm]
      rfl
    rwa [he] at h
  have hv {y : B} (h : LinearIndependent ℝ (fun i => e.vec i y) ∧
      ⊤ ≤ Submodule.span ℝ (Set.range fun i => e.vec i y)) (u : Fin r → Dual ℝ (W y))
      (z : Fin s → W y) (U : Tensor (W y) r s) : evaluate u z U =
        (powerMatrix r (Matrix.of fun a k => u a (e.vec k y)) * arrayOf (e.at' h) U *
          powerMatrix s (Matrix.of fun k j => e.dual k y (z j))) id id := by
    rw [evaluate_matrix (e.at' h)]
    simp only [e.at_apply,e.dual_eq h]
  have hx := δ.point e.basis
  have h₁ : powerDifferential r (P x) (P' + P x * e.Γ) =
      powerDifferential r (P x) P' + powerMatrix r (P x) * infinitesimal r e.Γ := by
    have h := powerDifferential_connection (r := r) (P x) 0 e.Γ
    rw [Matrix.zero_mul,sub_zero,infinitesimal_zero,Matrix.zero_mul,sub_zero] at h
    rw [powerDifferential_add,h]
  have h₂ : powerDifferential s (Q x) (Q' + -(e.Γ * Q x)) =
      powerDifferential s (Q x) Q' - infinitesimal s e.Γ * powerMatrix s (Q x) := by
    have h := powerDifferential_connection (r := s) (Q x) e.Γ 0
    rw [Matrix.mul_zero,zero_sub,infinitesimal_zero,Matrix.mul_zero,zero_sub] at h
    rw [powerDifferential_add,h,sub_eq_add_neg]
  have hc := δ.congr (((hP.power r).mul hF).mul (hQ.power s) id id)
    (g := fun y => evaluate (fun i => l i y) (fun j => Y j y) (F y)) (e.basis.mono fun y h => by
      rw [hv h,← e.array_eq F h])
  have h₃ (i : Fin r) : evaluate (update (fun i => l i x) i (l' i)) (fun j => Y j x) (F x) =
      (powerMatrix r ((P x).updateRow i (P' i)) * (e.array F x * powerMatrix s (Q x))) id id := by
    rw [hv hx,← e.array_eq F hx,Matrix.mul_assoc]
    refine congrArg (fun M : Matrix (Fin r) ι ℝ => ((powerMatrix r M * (e.array F x *
      powerMatrix s (Q x)) : Matrix (Fin r → Fin r) (Fin s → Fin s) ℝ) id id)) ?_
    ext a k
    by_cases ha : a = i
    · subst ha
      rw [Matrix.updateRow_self,Matrix.of_apply,update_self]
      rfl
    · rw [Matrix.updateRow_ne ha,Matrix.of_apply,update_of_ne ha]
      rfl
  have h₄ (j : Fin s) : evaluate (fun i => l i x) (update (fun j => Y j x) j (Y' j)) (F x) =
      (powerMatrix r (P x) * e.array F x *
        powerMatrix s ((Q x).updateCol j fun k => Q' k j)) id id := by
    rw [hv hx,← e.array_eq F hx]
    refine congrArg (fun M : Matrix ι (Fin s) ℝ => ((powerMatrix r (P x) * e.array F x *
      powerMatrix s M : Matrix (Fin r → Fin r) (Fin s → Fin s) ℝ) id id)) ?_
    ext k a
    by_cases ha : a = j
    · subst ha
      rw [Matrix.updateCol_self,Matrix.of_apply,update_self]
      rfl
    · rw [Matrix.updateCol_ne ha,Matrix.of_apply,update_of_ne ha]
      rfl
  have h₅ : evaluate (fun i => l i x) (fun j => Y j x) (e.tensor F D) =
      (powerMatrix r (P x) * covar e.Γ (e.array F x) D * powerMatrix s (Q x)) id id := by
    rw [hv hx,← e.arrayOf_tensor F D]
    rfl
  refine (congrArg (δ.has _) ?_).mp hc
  simp only [h₃,h₄]
  rw [← row_product,← column_product,h₅,← Matrix.add_apply,← Matrix.add_apply,h₁,h₂]
  refine congrFun (congrFun ?_ id) id
  simp only [covar,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

end MetricRule
end Curvature.Optical.AngularGeometry
