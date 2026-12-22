import Curvature.Optical.AngularGeometry.Contract
import Curvature.Optical.AngularGeometry.TensorLength
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Screen contractions in the transport rows

`st:fd114-1:contractions`. In a real inner product space the square-sum length of a covariant tensor
does not depend on the orthonormal basis. In such a basis the contraction with the inverse metric is
the sum over the basis and a vector has the components of its dual covector. The bounds are then the
array estimates of the calculus of lengths.
-/

open Finset Module
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form)
open Function (update)

section Cross

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {r s : ℕ}

/-- The contraction with the inverse metric of slot `i` of one tensor and slot `k` of another. -/
def cross (g : Form V) (i : Fin (r+1)) (k : Fin (s+1)) (F : V [×(r+1)]→L[ℝ] ℝ)
    (H : V [×(s+1)]→L[ℝ] ℝ) : V [×(r+s)]→L[ℝ] ℝ :=
  ∑ a, tprod (curry V i F (finBasis ℝ V a))
    (curry V k H (g.inverse ((finBasis ℝ V).coord a).toContinuousLinearMap))

/-- The contraction in an orthonormal family which spans the slot. -/
theorem cross_eq {ι : Type*} [Fintype ι] {g : Form V} (hg : g.IsInvertible)
    (hs : ∀ X Y, g X Y = g Y X) {Q : V →L[ℝ] V} {e : ι → V}
    (he : ∀ X, Q X = ∑ A, g X (e A) • e A) (i : Fin (r+1)) (k : Fin (s+1))
    {F : V [×(r+1)]→L[ℝ] ℝ} (hF : ∀ X m, curry V i F (Q X) m = curry V i F X m)
    (H : V [×(s+1)]→L[ℝ] ℝ) : cross g i k F H = frameCross e i k F H := by
  ext m
  let ℓ (F : V [×r]→L[ℝ] ℝ) : ℝ := F fun j => m (Fin.castAdd s j)
  let a : V →L[ℝ] ℝ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V) ℝ
    fun j => m (Fin.castAdd s j)).comp (curry V i F)
  let b : V →L[ℝ] ℝ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => V) ℝ
    fun j => m (Fin.natAdd r j)).comp (curry V k H)
  have h : cross g i k F H m = trace g (a.smulRight b) := by
    rw [cross,_root_.sum_apply]
    rfl
  rw [h,trace_eq hg hs he (A := a.smulRight b) fun X Y => ?_,frameCross,_root_.sum_apply]
  · rfl
  · change curry V i F (Q X) _ * _ = curry V i F X _ * _
    rw [hF]

end Cross

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {r s : ℕ}

/-- The square sum of a covector in an orthonormal basis. -/
theorem rowLength_dual [FiniteDimensional ℝ P] (e : OrthonormalBasis ι ℝ P) (U : P →L[ℝ] ℝ) :
    rowLength (fun c => U (e c)) = ‖U‖ := by
  have h (c : ι) : U (e c) = ⟪(InnerProductSpace.toDual ℝ P).symm U,e c⟫ := by
    rw [InnerProductSpace.toDual_symm_apply]
  have hs := e.sum_sq_norm_inner_left ((InnerProductSpace.toDual ℝ P).symm U)
  rw [rowLength]
  simp only [h]
  simp only [Real.norm_eq_abs,sq_abs] at hs
  rw [hs,Real.sqrt_sq (norm_nonneg _),LinearIsometryEquiv.norm_map]

/-- The square-sum length does not depend on the orthonormal basis. -/
theorem frameLength_basis [FiniteDimensional ℝ P] (e : OrthonormalBasis ι ℝ P)
    (e' : OrthonormalBasis κ ℝ P) : ∀ {r : ℕ} (F : P [×r]→L[ℝ] ℝ),
      frameLength e F = frameLength e' F := by
  have key : ∀ (r : ℕ) (F : P [×r]→L[ℝ] ℝ), frameLength e F ^ 2 = frameLength e' F ^ 2 := by
    intro r
    induction r with
    | zero =>
      intro F
      rw [frameLength_sq,frameLength_sq]
      simp only [Fintype.sum_unique]
      exact congrArg (fun m => F m ^ 2) (Subsingleton.elim _ _)
    | succ r ih =>
      intro F
      have h₁ : frameLength e F ^ 2 = ∑ c, frameLength e (curry P 0 F (e c)) ^ 2 := by
        rw [frameLength_slot e 0,sum_comm]
        exact sum_congr rfl fun c _ => (frameLength_sq e (curry P 0 F (e c))).symm
      have h₂ : frameLength e' F ^ 2 = ∑ x : Fin r → κ, ∑ c, curry P 0 F (e' c) (e' ∘ x) ^ 2 :=
        frameLength_slot e' 0 F
      have h₃ (x : Fin r → κ) : ∑ c, curry P 0 F (e c) (e' ∘ x) ^ 2 =
          ∑ c, curry P 0 F (e' c) (e' ∘ x) ^ 2 := by
        let U : P →L[ℝ] ℝ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => P) ℝ
          (e' ∘ x)).comp (curry P 0 F)
        have h := rowLength_sq fun c => U (e c)
        have h' := rowLength_sq fun c => U (e' c)
        rw [rowLength_dual] at h h'
        exact h.symm.trans h'
      rw [h₁,h₂]
      simp only [ih,frameLength_sq]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => h₃ x
  intro r F
  exact (pow_left_inj₀ (frameLength_nonneg _ _) (frameLength_nonneg _ _) two_ne_zero).mp (key r F)

/-! ### The statement in an inner product space -/

section Space

variable [FiniteDimensional ℝ P]

/-- The metric of the space as a bilinear form. -/
abbrev innerForm (P : Type*) [NormedAddCommGroup P] [InnerProductSpace ℝ P] : Form P := innerSL ℝ

theorem innerForm_invertible : (innerForm P).IsInvertible :=
  ⟨(InnerProductSpace.toDual ℝ P).toContinuousLinearEquiv,by ext X Y; rfl⟩

/-- The square-sum norm of a covariant tensor in an orthonormal basis. -/
def tensorLength (F : P [×r]→L[ℝ] ℝ) : ℝ := frameLength (stdOrthonormalBasis ℝ P) F

/-- The square-sum norm in any orthonormal basis. -/
theorem tensorLength_eq (e : OrthonormalBasis ι ℝ P) (F : P [×r]→L[ℝ] ℝ) :
    tensorLength F = √(∑ a : Fin r → ι, F (e ∘ a) ^ 2) := by
  rw [tensorLength,frameLength_basis _ e,frameLength_eq]

/-- The contraction with the inverse metric is the sum over an orthonormal basis. -/
theorem cross_basis (e : OrthonormalBasis ι ℝ P) (i : Fin (r+1)) (k : Fin (s+1))
    (F : P [×(r+1)]→L[ℝ] ℝ) (H : P [×(s+1)]→L[ℝ] ℝ) (m : Fin (r+s) → P) :
    cross (innerForm P) i k F H m =
      ∑ c, F (i.insertNth (e c) fun j => m (Fin.castAdd s j) : Fin (r+1) → P) *
        H (k.insertNth (e c) fun j => m (Fin.natAdd r j) : Fin (s+1) → P) := by
  rw [cross_eq innerForm_invertible (fun X Y => real_inner_comm Y X)
    (Q := ContinuousLinearMap.id ℝ P) (e := e) (fun X => ?_) i k (fun _ _ => rfl) H,
    frameCross,_root_.sum_apply]
  · rfl
  · refine (e.sum_repr X).symm.trans (sum_congr rfl fun c _ => ?_)
    rw [e.repr_apply_apply,real_inner_comm]
    rfl

/-- Contraction of one covariant slot in each of two tensors has norm at most the product of the
norms. -/
theorem cross_le (i : Fin (r+1)) (k : Fin (s+1)) (F : P [×(r+1)]→L[ℝ] ℝ)
    (H : P [×(s+1)]→L[ℝ] ℝ) :
    tensorLength (cross (innerForm P) i k F H) ≤ tensorLength F * tensorLength H := by
  have h : cross (innerForm P) i k F H = frameCross (stdOrthonormalBasis ℝ P) i k F H := by
    ext m
    rw [cross_basis (stdOrthonormalBasis ℝ P),frameCross,_root_.sum_apply]
    rfl
  rw [h]
  exact frameLength_cross _ i k F H

/-- The tensor product has norm equal to the product of the norms. -/
theorem tprod_length (F : P [×r]→L[ℝ] ℝ) (H : P [×s]→L[ℝ] ℝ) :
    tensorLength (tprod F H) = tensorLength F * tensorLength H := frameLength_tprod _ F H

/-- The action `J_{W,U}` of a vector `W` and a covector `U`. -/
def planeAction (W : P) (U : P →L[ℝ] ℝ) (F : P [×r]→L[ℝ] ℝ) : P [×r]→L[ℝ] ℝ :=
  action (innerSL ℝ W) U ((InnerProductSpace.toDual ℝ P).symm U) W F

/-- `(J_{W,U}F)_{a₁…a_r} = ∑_i ∑_c (W_{a_i}U^c - U_{a_i}W^c) F_{a₁…c…a_r}`. The sum is empty for
rank zero. -/
theorem planeAction_frame (e : OrthonormalBasis ι ℝ P) (W : P) (U : P →L[ℝ] ℝ)
    (F : P [×r]→L[ℝ] ℝ) (a : Fin r → ι) : planeAction W U F (e ∘ a) =
      ∑ i, ∑ c, (⟪W,e (a i)⟫ * U (e c) - U (e (a i)) * ⟪W,e c⟫) * F (e ∘ update a i c) := by
  have hu : (InnerProductSpace.toDual ℝ P).symm U = ∑ c, U (e c) • e c := by
    refine (e.sum_repr _).symm.trans (sum_congr rfl fun c _ => ?_)
    rw [e.repr_apply_apply,real_inner_comm,InnerProductSpace.toDual_symm_apply]
  have hW : W = ∑ c, innerSL ℝ W (e c) • e c := by
    refine (e.sum_repr _).symm.trans (sum_congr rfl fun c _ => ?_)
    rw [e.repr_apply_apply,real_inner_comm]
    rfl
  rw [planeAction,action_frame hu hW]
  simp only [Function.comp_update]
  rfl

theorem planeAction_zero (W : P) (U : P →L[ℝ] ℝ) (F : P [×0]→L[ℝ] ℝ) : planeAction W U F = 0 := by
  ext m
  rw [planeAction,action_apply]
  simp

/-- `|J_{W,U}F| ≤ 2j|W||U||F|` for every tensor of rank `j ≥ 0`. -/
theorem planeAction_le (W : P) (U : P →L[ℝ] ℝ) (F : P [×r]→L[ℝ] ℝ) :
    tensorLength (planeAction W U F) ≤ 2 * r * ‖W‖ * ‖U‖ * tensorLength F := by
  let e := stdOrthonormalBasis ℝ P
  have hu : (InnerProductSpace.toDual ℝ P).symm U = ∑ c, U (e c) • e c := by
    refine (e.sum_repr _).symm.trans (sum_congr rfl fun c _ => ?_)
    rw [e.repr_apply_apply,real_inner_comm,InnerProductSpace.toDual_symm_apply]
  have hW : W = ∑ c, innerSL ℝ W (e c) • e c := by
    refine (e.sum_repr _).symm.trans (sum_congr rfl fun c _ => ?_)
    rw [e.repr_apply_apply,real_inner_comm]
    rfl
  have h := frameLength_action (e := e) hu hW F
  rwa [rowLength_dual,rowLength_dual,innerSL_apply_norm] at h

end Space

end Curvature.Optical.AngularGeometry
