import Curvature.Recovery.Remainder.Small
import Curvature.Recovery.Order.TemporalRemainder

/-!
# The factors of the time derivative of the curl remainder

For `st:fd175-2:w-hessian`. All arrays in the source of `Δw`, `w = TE₀`, are compared with the lists
`X = (A,a,dB)`, `H = (X,A₀,TB)` and `Z = (𝐑,TA,dA,dA₀,d²B,dTB)`. A derivative of an entry of `H` is
an entry of `Z`. The time bracket gives `w ∈ Z + XH`, and a derivative of `w` belongs to `dZ + ZH`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Mat Setting)
open Optical.FixedFace (Dominated)

/-! ### Fixed linear maps -/

/-- The sum of the entries of an array over a finite family of index maps. -/
def gather {ι κ o : Type*} [Fintype ι] (e : ι → o → κ) : (κ → ℝ) →ₗ[ℝ] o → ℝ :=
  ∑ i, LinearMap.funLeft ℝ ℝ (e i)

theorem gather_apply {ι κ o : Type*} [Fintype ι] (e : ι → o → κ) (v : κ → ℝ) (b : o) :
    gather e v b = ∑ i, v (e i b) := by
  rw [gather,LinearMap.sum_apply,Finset.sum_apply]
  rfl

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*} {U : M → κ → ℝ}

/-- The terms `dTU`, `a TU` and `R dU` of the time bracket. -/
def bracketList (U : M → κ → ℝ) := joined (grad C (time C U))
  (joined (tensorField (accelerationField C) (time C U)) (tensorField (bracketField C) (grad C U)))

/-- The coefficients of the terms in the time bracket. -/
def bracketSum : (Fin 3 × κ ⊕ (Fin 3 × κ ⊕ (Fin 3 × Fin 3) × Fin 3 × κ) → ℝ) →ₗ[ℝ] Fin 3 × κ → ℝ :=
  LinearMap.funLeft ℝ ℝ Sum.inl + LinearMap.funLeft ℝ ℝ (Sum.inr ∘ Sum.inl) +
    gather fun (h : Fin 3) (b : Fin 3 × κ) => .inr (.inr ((b.1,h),(h,b.2)))

/-- `T d_iU = d_iTU + a_i TU + R_i^h d_hU` as one fixed linear map of the list. -/
theorem time_bracket_list (hU : SmoothArray I U) :
    time C (grad C U) = fun p => bracketSum (bracketList C U p) := by
  funext p ⟨i,b⟩
  refine (TimeSource.time_gradient C hU p i b).trans ?_
  rw [bracketSum,LinearMap.add_apply,LinearMap.add_apply,Pi.add_apply,Pi.add_apply,gather_apply]
  rfl

variable {B : Fin 3 → M → Mat} (hB : ∀ l u v, SmoothScalar I fun p => B l p u v)
include hB

/-- `w = TE₀` as one fixed linear map of `TA` and the list for `T dB`. -/
theorem error_time : time C (curlError C B) = fun p => errorMap
    (joined (time C (spatialField C)) (fun q => bracketSum (bracketList C (matrices B) q)) p) := by
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  funext p
  rw [error_projection C B,TimeSource.time_linear C errorMap
    ((fields_smooth C).1.joined hb.grad) p,TimeSource.time_joined,time_bracket_list C hb]
  rfl

end Slab

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- `w = TE₀` -/
abbrev errorTime (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) := Recovery.time x.C x.E₀

theorem smooth_errorTime (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I x.errorTime :=
  x.smooth_E₀.time

namespace Slot

/-! ### The entries of the lists -/

section Entries

theorem X_H : Below 0 (firstX.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)) bothH :=
  .left (fun x => x.smooth_firstX) _
theorem Y_H : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.secondY) bothH :=
  .right (fun x => x.smooth_secondY) _
theorem A_X : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.A) firstX :=
  .left (fun x => x.smooth_A) _
theorem a_X : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.a) firstX :=
  (Below.left (fun x => x.smooth_a) fun x => grad x.C x.B').trans
    (.right (fun x => x.smooth_a.joined x.smooth_B'.grad) _)
theorem dB_X : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => grad x.C x.B') firstX :=
  (Below.right (fun x => x.smooth_B'.grad) fun x => x.a).trans
    (.right (fun x => x.smooth_a.joined x.smooth_B'.grad) _)
theorem A₀_H : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.A₀) bothH :=
  (Below.left (fun x => x.smooth_A₀) fun x => x.TB).trans Y_H
theorem TB_H : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.TB) bothH :=
  (Below.right (fun x => x.smooth_TB) fun x => x.A₀).trans Y_H

/-- The second fundamental form is a projection of the connection. -/
theorem k_X : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.k) firstX := by
  have h := (A_X.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)).linear secondMap
  rwa [show (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) p => secondMap (x.A p)) = fun x => x.k from
    funext fun x => (second_projection x.C).symm] at h

theorem E₀_X : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.E₀) firstX := by
  have h := ((A_X.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)).joined dB_X).linear errorMap
  rwa [show (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) p => errorMap (joined x.A (grad x.C x.B') p)) =
    fun x => x.E₀ from funext fun x => (error_projection x.C x.B.B).symm] at h

theorem bracket_H : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => bracketField x.C) bothH := by
  have h := (Below.refl (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_bothH)).linear bracketMap
  rwa [show (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) p => bracketMap (x.bothH p)) =
    fun x => bracketField x.C from funext fun x => (bracket_projection x).symm] at h

/-- The index of an entry of the full connection in `H`. -/
def fullIndex (a : Fin 4 × Fin 4 × Fin 4) :
    ((Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 ⊕ Fin 3 × Fin 3 × Fin 4 × Fin 4)) ⊕
      ((Unit × Fin 4 × Fin 4) ⊕ Fin 3 × Fin 4 × Fin 4) :=
  Fin.cases (.inr (.inl ((),a.2))) (fun i => .inl (.inl (i,a.2))) a.1

theorem full_H : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => connectionField x.C) bothH := by
  have h := (Below.refl (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_bothH)).linear
    (LinearMap.funLeft ℝ ℝ fullIndex)
  rwa [show (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) p =>
    LinearMap.funLeft ℝ ℝ fullIndex (x.bothH p)) = fun x => connectionField x.C from
      funext fun x => funext fun p => funext fun ⟨μ,b⟩ => by
        refine Fin.cases ?_ (fun i => ?_) μ <;> rfl] at h

private theorem smooth_tail (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :
    SmoothArray x.I (joined (jet x.C 2 x.B') (grad x.C x.TB)) ∧
    SmoothArray x.I (joined (grad x.C x.A₀) (joined (jet x.C 2 x.B') (grad x.C x.TB))) ∧
    SmoothArray x.I (joined (grad x.C x.A)
      (joined (grad x.C x.A₀) (joined (jet x.C 2 x.B') (grad x.C x.TB)))) ∧
    SmoothArray x.I (joined x.TA (joined (grad x.C x.A)
      (joined (grad x.C x.A₀) (joined (jet x.C 2 x.B') (grad x.C x.TB))))) :=
  have h₁ := (x.smooth_B'.jet (C := x.C) 2).joined (x.smooth_TB.grad (C := x.C))
  have h₂ := (x.smooth_A₀.grad (C := x.C)).joined h₁
  have h₃ := (x.smooth_A.grad (C := x.C)).joined h₂
  ⟨h₁,h₂,h₃,x.smooth_TA.joined h₃⟩

theorem R_Z : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.R) allZ :=
  .left (fun x => x.smooth_R) _
theorem TA_Z : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.TA) allZ :=
  (Below.left (fun x => x.smooth_TA) _).trans (.right (fun x => (smooth_tail x).2.2.2) _)
theorem dA_Z : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => grad x.C x.A) allZ :=
  (Below.left (fun x => x.smooth_A.grad) _).trans ((Below.right (fun x => (smooth_tail x).2.2.1)
    _).trans (.right (fun x => (smooth_tail x).2.2.2) _))
theorem dA₀_Z : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => grad x.C x.A₀) allZ :=
  (Below.left (fun x => x.smooth_A₀.grad) _).trans ((Below.right (fun x => (smooth_tail x).2.1)
    _).trans ((Below.right (fun x => (smooth_tail x).2.2.1) _).trans
      (.right (fun x => (smooth_tail x).2.2.2) _)))
theorem ddB_Z : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => jet x.C 2 x.B') allZ :=
  (Below.left (fun x => x.smooth_B'.jet 2) _).trans ((Below.right (fun x => (smooth_tail x).1)
    _).trans ((Below.right (fun x => (smooth_tail x).2.1) _).trans
      ((Below.right (fun x => (smooth_tail x).2.2.1) _).trans
        (.right (fun x => (smooth_tail x).2.2.2) _))))
theorem dTB_Z : Below 0 (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => grad x.C x.TB) allZ :=
  (Below.right (fun x => x.smooth_TB.grad) _).trans ((Below.right (fun x => (smooth_tail x).1)
    _).trans ((Below.right (fun x => (smooth_tail x).2.1) _).trans
      ((Below.right (fun x => (smooth_tail x).2.2.1) _).trans
        (.right (fun x => (smooth_tail x).2.2.2) _))))

/-- A derivative of an entry of `H` is an entry of `Z`. -/
theorem H_succ (i : ℕ) :
    jetLength (i + 1) (bothH.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)) ≲ jetLength i allZ := by
  have hj {κ κ' : Type} [Fintype κ] [Fintype κ']
      {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
      {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ' → ℝ}
      (h : jetLength (i + 1) U ≲ jetLength i allZ) (h' : jetLength (i + 1) V ≲ jetLength i allZ) :
      jetLength (i + 1) (fun x => joined (U x) (V x)) ≲ jetLength i allZ :=
    .le_of (fun z => (jetLength_joined (i + 1) U V z).1) (h.add h')
  have hA := dA_Z.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m).le i
  have hA₀ := dA₀_Z.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m).le i
  have hB := ddB_Z.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m).le i
  have hT := dTB_Z.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m).le i
  rw [jetLength_grad] at hA hA₀ hT
  rw [jetLength_jet] at hB
  have ha : jetLength (i + 1) (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.a) ≲
      jetLength i allZ := by
    have h := jetLength_linear (Λ := Λ) (m := m) (U := fun x => x.A₀) accelerationMap
      (fun x => x.smooth_A₀) (i + 1)
    rw [show (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) p => accelerationMap (x.A₀ p)) =
      fun x => x.a from funext fun x => (acceleration_projection x.C).symm] at h
    exact h.trans hA₀
  have hB' : jetLength (i + 1) (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => grad x.C x.B') ≲
      jetLength i allZ := by
    rw [jetLength_grad]
    exact hB
  exact hj (hj hA (hj ha hB')) (hj hA₀ hT)

theorem X_succ (i : ℕ) :
    jetLength (i + 1) (firstX.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)) ≲ jetLength i allZ :=
  (X_H.le (i + 1)).trans (H_succ i)

section Derivatives

variable {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}

/-- A derivative of an array of the type `H` is of the type `Z`. -/
theorem grad_H (h : Below 0 U bothH) : Below 0 (fun x => grad x.C (U x)) allZ := h.grad H_succ

/-- A derivative of an array of the type `Z` is of the type `dZ`. -/
theorem grad_Z (h : Below 0 U allZ) : Below 1 (fun x => grad x.C (U x)) allZ :=
  h.grad fun _ => .refl _

/-- Two derivatives of an array of the type `H` are of the type `dZ`. -/
theorem jet_H (h : Below 0 U bothH) : Below 1 (fun x => jet x.C 2 (U x)) allZ :=
  h.jet 2 fun i => H_succ (i + 1)

end Derivatives

end Entries

/-! ### The time derivative of the remainder -/

section Velocity

variable {p : ℝ≥0∞} {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
  {f : (Σ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.leaf) → ℝ≥0∞} {i : ℕ} (hp : 1 ≤ p)
include hp

/-- `w ∈ Z + XH` with derivatives. -/
theorem errorTime_small (h₁ : Small p G fun z => f z * jetLength i allZ z)
    (h₂ : ∀ r s, r + s = i → Small p G fun z =>
      f z * (jetLength r firstX z * jetLength s bothH z)) :
    Small p G fun z => f z * jetLength i errorTime z := by
  have hb (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I (bracketField x.C) :=
    bracket_H.smooth x
  have h₃ : Small p G fun z => f z * jetLength i
      (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => bracketList x.C x.B') z :=
    Small.joined hp (Small.below dTB_Z h₁) (Small.joined hp (Small.two hp a_X TB_H h₂)
      (Small.two hp bracket_H dB_X fun r s h => (h₂ s r (by omega)).congr fun z =>
        congrArg (f z * ·) (mul_comm _ _)))
  have h₄ : Small p G fun z => f z * jetLength i (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) q =>
      errorMap (joined x.TA (fun q => bracketSum (bracketList x.C x.B' q)) q)) z := by
    have hs (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : SmoothArray x.I (bracketList x.C x.B') :=
      x.smooth_TB.grad.joined ((x.smooth_a.tensor x.smooth_TB).joined
        ((hb x).tensor x.smooth_B'.grad))
    refine Small.linear (fun x => x.smooth_TA.joined (linear_smooth bracketSum (hs x))) errorMap
      (Small.joined hp (Small.below TA_Z h₁) (Small.linear hs bracketSum h₃))
  rwa [show (fun (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) q =>
    errorMap (joined x.TA (fun q => bracketSum (bracketList x.C x.B' q)) q)) = errorTime from
      funext fun x => (error_time x.C x.B.smooth).symm] at h₄

/-- `dw ∈ dZ + ZH` with derivatives. -/
theorem errorTime_succ (h₁ : Small p G fun z => f z * jetLength (i + 1) allZ z)
    (h₂ : ∀ r s, r + s = i → Small p G fun z =>
      f z * (jetLength r allZ z * jetLength s bothH z)) :
    Small p G fun z => f z * jetLength (i + 1) errorTime z := by
  refine errorTime_small hp h₁ fun r s h => ?_
  cases r with
  | zero =>
    obtain rfl : s = i + 1 := by omega
    refine Small.mono (h₂ i 0 rfl) ((Dominated.refl f).mul ?_)
    refine .trans ((X_H.le 0).mul (H_succ i)) (.of_le fun z => ?_)
    exact (mul_comm _ _).le
  | succ r =>
    exact (h₂ r s (by omega)).mono ((Dominated.refl f).mul ((X_succ r).mul (.refl _)))

end Velocity

end Slot

end SpatialLeaf

end Curvature.Recovery
