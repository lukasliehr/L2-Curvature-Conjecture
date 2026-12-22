import Curvature.Tensor.Derivative.Slots
import Curvature.LinearAlgebra.Inverse
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Derivatives of real functions in one direction

For `st:fm114-1:metric-projection`. A derivative at a point is recorded by the chain rule with
functions of finitely many variables. The two instances are the derivative of a function on a
manifold in a tangent direction and the one-sided time derivative on an interval. The calculus of
component matrices only uses this rule and so covers both.
-/

open Filter Set
open scoped Topology Manifold ContDiff
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Tensor (powerMatrix powerDifferential infinitesimal)

/-- A derivative of real functions at a point in a fixed direction. -/
structure Direction {B : Type*} (x : B) where
  near : Filter B
  point : ∀ {p : B → Prop}, (∀ᶠ y in near, p y) → p x
  has : (B → ℝ) → ℝ → Prop
  unique : ∀ {f : B → ℝ} {a b : ℝ}, has f a → has f b → a = b
  congr : ∀ {f g : B → ℝ} {a : ℝ}, has f a → (∀ᶠ y in near, g y = f y) → has g a
  chain : ∀ {ι : Type} [Fintype ι] {f : ι → B → ℝ} {a : ι → ℝ} {φ : (ι → ℝ) → ℝ}
    {φ' : (ι → ℝ) →L[ℝ] ℝ}, (∀ i, has (f i) (a i)) → HasFDerivAt φ φ' (fun i => f i x) →
      has (fun y => φ fun i => f i y) (φ' a)

namespace Direction

section Instances

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative in the direction of a tangent vector. -/
def tangent (I : ModelWithCorners ℝ E H) {x : M} (v : TangentSpace I x) : Direction x where
  near := 𝓝 x
  point h := h.self_of_nhds
  has f a := MDifferentiableAt I 𝓘(ℝ,ℝ) f x ∧ mvfderiv I f x v = a
  unique h k := h.2.symm.trans k.2
  congr {f g a} h hg := by
    have he : mvfderiv I g x = mvfderiv I f x := Filter.EventuallyEq.mfderiv_eq hg
    exact ⟨h.1.congr_of_eventuallyEq hg,(DFunLike.congr_fun he v).trans h.2⟩
  chain {ι _ f a φ φ'} h hφ := by
    classical
    let e (i : ι) : ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i
    have hs (y : M) : (∑ i, fun y => e i (f i y)) y = fun i => f i y := by
      rw [Finset.sum_apply]
      exact Finset.univ_sum_single (fun i => f i y)
    have hd : HasMFDerivAt I 𝓘(ℝ,ι → ℝ) (∑ i, fun y => e i (f i y)) x
        (∑ i, (e i).comp (mvfderiv I (f i) x)) :=
      HasMFDerivAt.sum fun i _ =>
        (e i).hasFDerivAt.hasMFDerivAt.comp x (h i).1.hasMFDerivAt
    have hφ' : HasFDerivAt φ φ' ((∑ i, fun y => e i (f i y)) x) := by rwa [hs]
    have hc := hφ'.hasMFDerivAt.comp x hd
    have he : φ ∘ (∑ i, fun y => e i (f i y)) = fun y => φ fun i => f i y :=
      funext fun y => congrArg φ (hs y)
    rw [he] at hc
    refine ⟨hc.mdifferentiableAt,(DFunLike.congr_fun hc.mfderiv v).trans ?_⟩
    change φ' ((∑ i, (e i).comp (mvfderiv I (f i) x)) v) = _
    rw [_root_.sum_apply]
    refine congrArg φ' (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Finset.univ_sum_single a))
    exact congrArg (e i) (h i).2

/-- The one-sided derivative on a set of times. -/
def time {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (hu : UniqueDiffWithinAt ℝ J t) : Direction t where
  near := 𝓝[J] t
  point h := h.self_of_nhdsWithin ht
  has f a := HasDerivWithinAt f a J t
  unique h k := (h.derivWithin hu).symm.trans (k.derivWithin hu)
  congr h hg := h.congr_of_eventuallyEq hg (hg.self_of_nhdsWithin ht)
  chain h hφ := hφ.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mpr h)

end Instances

section Rules

variable {B : Type*} {x : B} (δ : Direction x) {f g : B → ℝ} {a b : ℝ} {ι : Type} [Fintype ι]

theorem const (c : ℝ) : δ.has (fun _ => c) 0 :=
  δ.chain (ι := Empty) (f := fun i => i.elim) (a := fun i => i.elim) (φ := fun _ => c) (φ' := 0)
    (fun i => i.elim) (hasFDerivAt_const c _)

variable {δ}

theorem add (hf : δ.has f a) (hg : δ.has g b) : δ.has (fun y => f y + g y) (a + b) := by
  have h : HasFDerivAt (fun m : Fin 2 → ℝ => m 0 + m 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) (fun i => ![f,g] i x) :=
    (hasFDerivAt_apply _ _).add (hasFDerivAt_apply _ _)
  exact δ.chain (f := ![f,g]) (a := ![a,b]) (fun i => by fin_cases i <;> assumption) h

theorem mul (hf : δ.has f a) (hg : δ.has g b) :
    δ.has (fun y => f y * g y) (a * g x + f x * b) := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 fun i => ![f,g] i x).mul
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 fun i => ![f,g] i x)
  have hc := δ.chain (f := ![f,g]) (a := ![a,b]) (fun i => by fin_cases i <;> assumption) h
  have he : a * g x + f x * b = (f x • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 1 + g x • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 => ℝ) 0) ![a,b] := by
    change _ = f x * b + g x * a
    ring
  rw [he]
  exact hc

theorem sum {f : ι → B → ℝ} {a : ι → ℝ} (h : ∀ i, δ.has (f i) (a i)) :
    δ.has (fun y => ∑ i, f i y) (∑ i, a i) := by
  have hd : HasFDerivAt (fun m : ι → ℝ => ∑ i, m i)
      (∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) (fun i => f i x) :=
    .fun_sum fun i _ => hasFDerivAt_apply i _
  have hc := δ.chain h hd
  rwa [_root_.sum_apply] at hc

theorem prod [DecidableEq ι] {f : ι → B → ℝ} {a : ι → ℝ} (h : ∀ i, δ.has (f i) (a i)) :
    δ.has (fun y => ∏ i, f i y) (∑ i, (∏ j ∈ Finset.univ.erase i, f j x) * a i) := by
  have hc := δ.chain h (hasFDerivAt_finsetProd (𝕜 := ℝ) (u := (Finset.univ : Finset ι))
    (x := fun i => f i x))
  rwa [_root_.sum_apply] at hc

end Rules

/-! ### Matrices of functions -/

section Matrices

variable {B : Type*} {x : B} (δ : Direction x) {ι κ τ : Type}

/-- Every entry of a matrix has the indicated derivative. -/
def Var (P : B → Matrix ι κ ℝ) (D : Matrix ι κ ℝ) : Prop := ∀ i j, δ.has (fun y => P y i j) (D i j)

variable {δ} {P : B → Matrix ι κ ℝ} {Q : B → Matrix κ τ ℝ} {M : Matrix ι κ ℝ} {N : Matrix κ τ ℝ}

theorem Var.congr {P' : B → Matrix ι κ ℝ} (h : δ.Var P M) (he : ∀ᶠ y in δ.near, P' y = P y) :
    δ.Var P' M := fun i j => δ.congr (h i j) (he.mono fun y hy => by rw [hy])

theorem Var.unique {M' : Matrix ι κ ℝ} (h : δ.Var P M) (h' : δ.Var P M') : M = M' :=
  Matrix.ext fun i j => δ.unique (h i j) (h' i j)

theorem Var.mul [Fintype κ] (h : δ.Var P M) (k : δ.Var Q N) :
    δ.Var (fun y => P y * Q y) (M * Q x + P x * N) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact Direction.sum fun a => Direction.mul (h i a) (k a j)

theorem Var.power (h : δ.Var P M) (n : ℕ) :
    δ.Var (fun y => powerMatrix n (P y)) (powerDifferential n (P x) M) := by
  intro I J
  simpa only [powerMatrix,powerDifferential,Matrix.of_apply] using prod fun i => h (I i) (J i)

variable [Fintype ι] [DecidableEq ι]

theorem Var.connection_power [Fintype κ] [DecidableEq κ] (n : ℕ) {A : Matrix ι ι ℝ}
    {C : Matrix κ κ ℝ} (h : δ.Var P (P x * C - A * P x)) :
    δ.Var (fun y => powerMatrix n (P y))
      (powerMatrix n (P x) * infinitesimal n C - infinitesimal n A * powerMatrix n (P x)) := by
  have ha := Tensor.matrixJet_linear (P x) (P x * C - A * P x)
  have he := ((ha.connection_power n).unique (ha.power n) (Eventually.of_forall fun _ => rfl)).2
  rw [he]
  exact h.power n

open scoped Matrix.Norms.Elementwise in
/-- The inverse of a matrix has a derivative as long as the determinant is nonzero. -/
theorem Var.inverse {G : B → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} (h : δ.Var G D)
    (hd : (G x).det ≠ 0) : ∃ N : Matrix ι ι ℝ, δ.Var (fun y => (G y)⁻¹) N := by
  have ho := (matrix_inverse ι).1.mem_nhds hd
  have hi := ((matrix_inverse ι).2.1.contDiffAt ho).differentiableAt (by simp)
  let e : (ι × ι → ℝ) →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun m => Matrix.of fun i j => m (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun m => m i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨Matrix.of fun i j => (p i j).comp ((fderiv ℝ (fun A : Matrix ι ι ℝ => A⁻¹) (G x)).comp e)
    fun q => D q.1 q.2,fun i j => ?_⟩
  have hc : HasFDerivAt (fun m : ι × ι → ℝ => p i j (e m)⁻¹)
      ((p i j).comp ((fderiv ℝ (fun A : Matrix ι ι ℝ => A⁻¹) (G x)).comp e))
      (fun q : ι × ι => G x q.1 q.2) :=
    (p i j).hasFDerivAt.comp _ ((show HasFDerivAt (fun A : Matrix ι ι ℝ => A⁻¹) _
      (e fun q : ι × ι => G x q.1 q.2) from hi.hasFDerivAt).comp _ e.hasFDerivAt)
  exact δ.chain (f := fun (q : ι × ι) y => G y q.1 q.2) (fun q => h q.1 q.2) hc

end Matrices

end Direction
end Curvature.Optical.AngularGeometry
