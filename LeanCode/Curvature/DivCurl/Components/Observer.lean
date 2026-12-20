import Curvature.DivCurl.Notation.Components
import Curvature.Geometry.Bianchi

/-!
# Observer norm on an adapted ambient frame

The observer convention of `st:weighted-divcurl:vacuum` and
`st:weighted-divcurl:components` uses all four ordered slots.
-/

noncomputable section

open Module
open scoped Manifold

namespace Curvature.DivCurl

/-- An orthonormal array has one ordered component per ambient slot.
The expression on the left may use any basis to compute the inverse metric. -/
theorem observer_contract_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {g : LinearMap.BilinForm ℝ V}
    {B : Basis Slot ℝ V} (hB : Observer.LorentzFrame g B 0) (c : Basis κ ℝ V)
    (A : MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ) :
    Observer.contract (Observer.form g (B 0)) c A A =
      spacetimeNorm (fun i j k l ↦ A ![B i, B j, B k, B l]) ^ 2 := by
  rw [hB.ortho.contract_eq_sq, spacetimeNorm_sq]
  simp only [sum_tuples_succ, Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  let v : Fin 4 → Slot := Fin.cons i (Fin.cons j (Fin.cons k (Fin.cons l Fin.elim0)))
  have he : (fun a : Fin 4 ↦ B (v a)) = ![B i, B j, B k, B l] := by
    funext a
    fin_cases a <;> rfl
  exact congrArg (fun w ↦ A w ^ 2) he

/-- Comparison with the intrinsic observer construction in an arbitrary
ambient model, including points lying on a face. -/
theorem observerSq_eq_spacetimeNorm_sq {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    {g : BilinearField I N} (hg : SmoothMetric I g) {p : N} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {B : Basis Slot ℝ (TangentSpace I p)}
    (hB : Observer.LorentzFrame (g p).toBilinForm B 0) (c : Basis κ ℝ (TangentSpace I p)) :
    hg.observerSq 0 (B 0) c =
      spacetimeNorm (fun i j k l ↦ hg.four p (B i) (B j) (B k) (B l)) ^ 2 :=
  observer_contract_eq hB c (hg.jet 0 p).toMultilinearMap

/-- The order-zero array norm coincides with the earlier Weyl convention. -/
theorem spacetimeNorm_eq_observerNorm (R : Components) :
    spacetimeNorm R = WeylArray.observerNorm R := rfl

end Curvature.DivCurl
