import Curvature.Cartan.Slab
import Curvature.Connection.Cartan

/-!
# Matrix decomposition in the Cartan frame

Lemma 122.12 (`st:cartan-wave:decomposition`). The temporal component
of the leading field is zero. All four connection components remain
in the bracket and the commutator.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan.Potential
open Connection (Setting Mat Skew lower matrix D comm)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} (P : Potential I M) (C : Setting I g t)

def leading (a : Slot) : M → Mat := Fin.cases 0 (P.curl C) a

def errorForm (a : Slot) : M → Mat := Fin.cases (C.A 0) (P.error C) a

def Zmat (a b : Slot) (p : M) : Mat :=
  matrix (D I (C.e a)) (P.errorForm C b) p -
  matrix (D I (C.e b)) (P.errorForm C a) p -
  (∑ e, C.structureCoeff a b e p • C.A e p) + comm (C.A a p) (C.A b p)

def Z (p : M) : Components := fun a b => lower (P.Zmat C a b p)

theorem split (a : Slot) (p : M) : C.A a p = P.leading C a p + P.errorForm C a p := by
  cases a using Fin.cases with
  | zero => exact (zero_add _).symm
  | succ i =>
    change C.A i.succ p = P.curl C i p + (C.A i.succ p - P.curl C i p)
    abel

theorem smooth_leading (a i j : Slot) : SmoothScalar I (fun p => P.leading C a p i j) := by
  cases a using Fin.cases with
  | zero => exact SmoothScalar.constant _
  | succ m => exact P.smooth_curl C m i j

theorem smooth_errorForm (a i j : Slot) : SmoothScalar I (fun p => P.errorForm C a p i j) := by
  cases a using Fin.cases with
  | zero => exact C.smooth_A 0 i j
  | succ m => exact P.smooth_error C m i j

theorem skew_leading (a : Slot) (p : M) : Skew (P.leading C a p) := by
  cases a using Fin.cases with
  | zero =>
    change Skew 0
    intro i j
    simp [lower]
  | succ m => exact P.skew_curl C m p

theorem split_derivative (a b : Slot) (p : M) :
    matrix (D I (C.e a)) (C.A b) p =
      matrix (D I (C.e a)) (P.leading C b) p + matrix (D I (C.e a)) (P.errorForm C b) p := by
  ext i j
  have he : (fun q => C.A b q i j) =
      fun q => P.leading C b q i j + P.errorForm C b q i j := by
    funext q; rw [P.split C b q,Matrix.add_apply]
  simp only [Connection.matrix,Matrix.of_apply,Matrix.add_apply,D,he,
    mvfderiv_fun_add ((P.smooth_leading C b i j).mdifferentiable p)
      ((P.smooth_errorForm C b i j).mdifferentiable p),add_apply]

theorem decomposition (a b : Slot) (p : M) :
    C.F a b p = matrix (D I (C.e a)) (P.leading C b) p -
      matrix (D I (C.e b)) (P.leading C a) p + P.Zmat C a b p := by
  rw [C.cartan_frame,P.split_derivative C a b,P.split_derivative C b a,Zmat]
  abel

theorem first (a b : Slot) (p : M) : P.Zmat C a b p = -P.Zmat C b a p := by
  have h : C.F a b p = -C.F b a p := C.Fform_alt p _ _
  rw [P.decomposition C a b,P.decomposition C b a,neg_add,neg_sub] at h
  exact add_left_cancel h

theorem second (a b : Slot) (p : M) : Skew (P.Zmat C a b p) := by
  intro i j
  have h : lower (C.F a b p) i j = -lower (C.F a b p) j i := by
    rw [← C.four_eq_F,← C.four_eq_F,C.metric.four_swap_last]
  have hs (a b : Slot) : Skew (matrix (D I (C.e a)) (P.leading C b) p) :=
    Connection.word_skew [C.e a] (P.skew_leading C b) p
  rw [P.decomposition C a b] at h
  have h₁ := hs a b i j
  have h₂ := hs b a i j
  simp only [lower,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,mul_add,mul_sub] at h h₁ h₂ ⊢
  linarith only [h,h₁,h₂]

theorem Z_skew (p : M) (a b i j : Slot) :
    P.Z C p a b i j = -P.Z C p b a i j ∧ P.Z C p a b i j = -P.Z C p a b j i := by
  refine ⟨?_,P.second C a b p i j⟩
  simp only [Z,lower,Matrix.of_apply,P.first C a b p,Matrix.neg_apply,mul_neg]

end Curvature.Cartan.Potential
