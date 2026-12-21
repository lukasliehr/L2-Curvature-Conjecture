import Curvature.ScalarRegion.ConnectionProducts.Components
import Curvature.ScalarRegion.ConnectionProducts.Jet
import Curvature.ScalarRegion.Setting.Graph

/-!
# Covariant derivatives on all moving-frame components

Lemma 124.8 (`st:fm187-1:connection-products`). The upper-slot
actions use the connection matrix, and the lower-slot actions use
its negative transpose. The curvature specializations include every
previous derivative slot and apply also at a cap.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Chart Cap
open Connection (Setting Mat sign)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {p : M}
    (C : Setting I g t) (b : Basis Slot ℝ E)
    {r s : ℕ} {Z : Ambient I M r s} {O : Set M}

theorem scalar_rep (hz : Cartan.TensorSmoothOn I b Z O) (hp : p ∈ O) (a : M)
    (ha : p ∈ (extChartAt I a).source) (i : Fin r → Slot) (j : Fin s → Slot) :
    ∃ τ U, ScalarRepresentative I (fun q => array C Z q i j) a p τ U := by
  obtain ⟨F⟩ := frame_rep C ha
  obtain ⟨R⟩ := hz.rep C.atlas C.metric.toSmoothMetric hp a ha
  exact ⟨_,_,F.scalar R i j⟩

theorem frame_derivative (hz : Cartan.TensorSmoothOn I b Z O) (hp : p ∈ O)
    (X : TangentSpace I p) :
    componentArray (C.frame p) (Tensor.insert 0 X (localDerivative C.atlas g b Z p)) =
      directions C Z p X + curvatureAction (C.Aform p X) (array C Z p) := by
  obtain ⟨F⟩ := frame_rep C (mem_extChartAt_source p)
  obtain ⟨R⟩ := hz.rep C.atlas C.metric.toSmoothMetric hp p (mem_extChartAt_source p)
  rw [← F.array_derivative R X,covar,curvatureAction]
  abel

theorem frame_entries (hz : Cartan.TensorSmoothOn I b Z O) (hp : p ∈ O)
    (a : Slot) (i : Fin r → Slot) (j : Fin s → Slot) :
    array C (localDerivative C.atlas g b Z) p i (Fin.cons a j) =
      Connection.D I (C.e a) (fun q => array C Z q i j) p +
        curvatureAction (C.A a p) (array C Z p) i j := by
  have h := congrArg (fun A => A i j) (frame_derivative C b hz hp (C.e a p))
  simp only [componentArray,Matrix.of_apply,Setting.e,insert_basis,Matrix.add_apply] at h
  exact h

theorem jet_component (n : ℕ) (J : Fin (4+n) → Slot) (p : M) :
    array C (C.metric.jetTensor n) p Fin.elim0 J =
      C.metric.jet n p (fun k => C.e (J k) p) := by
  letI := tangent_finite I p
  rw [array,componentArray,Matrix.of_apply,components_eq_evaluate,← covariant_apply,
    SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]
  rfl

include b in
theorem jet_along (n : ℕ) (J : Fin (4+n) → Slot) (p : M) (X : TangentSpace I p) :
    mvfderiv I (fun q => C.metric.jet n q (fun k => C.e (J k) q)) p X =
      C.metric.jet (n+1) p (Fin.cons X (fun k => C.e (J k) p)) +
      ∑ i, ∑ k, C.Aform p X k (J i) *
        C.metric.jet n p (fun l => C.e (Function.update J i k l) p) := by
  have hz := Cartan.curvature_smooth C.atlas C.metric.toSmoothMetric b univ n
  have hh := congrArg (fun A => A Fin.elim0 J)
    (frame_derivative C b hz (mem_univ p) X)
  letI := tangent_finite I p
  rw [derivative_jet C.atlas C.metric.toSmoothMetric b n] at hh
  have hi : componentArray (C.frame p) (Tensor.insert 0 X (C.metric.jetTensor (n+1) p))
      Fin.elim0 J = C.metric.jet (n+1) p (Fin.cons X (fun k => C.e (J k) p)) := by
    rw [componentArray,Matrix.of_apply,insert_first]
    let v := fun k => C.e (J k) p
    let L := (C.metric.jet (n+1) p).toMultilinearMap.toLinearMap (Fin.cons X v) 0
    have hl (u : TangentSpace I p) : L u = C.metric.jet (n+1) p (Fin.cons u v) := by
      change C.metric.jet (n+1) p (Function.update (Fin.cons X v) 0 u) = _
      rw [Fin.update_cons_zero]
    have H := congrArg L ((C.frame p).sum_repr X)
    rw [map_sum,hl X] at H
    refine Eq.trans ?_ H
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,smul_eq_mul,hl,Basis.dualBasis_apply]
    apply congrArg ((C.frame p).repr X k * ·)
    have h₀ := jet_component C (n+1) (Fin.cons k J) p
    have he : (fun l => C.e (Fin.cons (α := fun _ => Slot) k J l) p) =
        Fin.cons (C.e k p) (fun l => C.e (J l) p) := by
      funext l; cases l using Fin.cases <;> rfl
    exact h₀.trans (congrArg (C.metric.jet (n+1) p) he)
  simp only [hi,Matrix.add_apply,directions,Matrix.of_apply,curvatureAction_apply,
    Finset.univ_eq_empty,Finset.sum_empty,zero_sub,jet_component,← sub_eq_add_neg] at hh
  exact (sub_eq_iff_eq_add.mp hh.symm)

include b in
theorem jet_derivative (n : ℕ) (J : Fin (4+n) → Slot) (a : Slot) (p : M) :
    Connection.D I (C.e a) (fun q => C.metric.jet n q (fun k => C.e (J k) q)) p =
      C.metric.jet (n+1) p (fun k => C.e (Fin.cons (α := fun _ => Slot) a J k) p) +
      ∑ i, ∑ k, C.A a p k (J i) *
        C.metric.jet n p (fun l => C.e (Function.update J i k l) p) := by
  have h : Fin.cons (C.e a p) (fun k => C.e (J k) p) =
      (fun k => C.e (Fin.cons (α := fun _ => Slot) a J k) p) := by
    funext k; cases k using Fin.cases <;> rfl
  rw [Connection.D,jet_along C b]
  exact congrArg (· + _) (congrArg (C.metric.jet (n+1) p) h)

end Curvature.ScalarRegion.ConnectionProducts
