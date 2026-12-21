import Curvature.DivCurl.Recovery.Regular
import Curvature.Introduction.Size.Ricci

/-!
# Differentiating normal and spatial insertions in a product chart

For `st:a21-intrinsic-recovery:bounds`, in coordinates straightening the
hypersurface the normal and the inclusion are constant on the slice.
The Christoffel terms for the spatial connection cancel the tangential
parts of the ambient ones. Every old slot gives one remaining term.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Tensor.WeightedContractions Chart

variable {s : ℕ} (τ : Finset (Fin s))

/-- The entry to be subtracted in an old slot. Here `S` is the vector
obtained by raising the covector `k` in the direction of differentiation. -/
def correction {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : W) (L : V →ₗ[ℝ] W)
    (k : V → ℝ) (S : V) (v : Fin (s - τ.card) → V) (i : Fin s) : W :=
  Sum.elim (fun _ => L S) (fun l => k (v l) • T) ((slotOrder τ).symm i)

namespace Insertion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : F) (L : E →L[ℝ] F)

/-- With fixed normal and inclusion, restriction is continuous linear
also in rank zero. -/
def restrict : (F [×s]→L[ℝ] ℝ) →L[ℝ] (E [×(s - τ.card)]→L[ℝ] ℝ) :=
  let C := (ContinuousMultilinearMap.curryFinFinset ℝ F ℝ
    (s := τ) rfl (spatial_card τ)).toContinuousLinearEquiv.toContinuousLinearMap
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin τ.card => F)
    (F [×(s - τ.card)]→L[ℝ] ℝ) (fun _ => T)
  (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin (s - τ.card) => L)).comp (A.comp C)

theorem restrict_apply (A : F [×s]→L[ℝ] ℝ) (v : Fin (s - τ.card) → E) :
    restrict τ T L A v = A (arguments τ T L.toLinearMap v) := rfl

theorem arguments_update (v : Fin (s - τ.card) → E) (i : Fin (s - τ.card)) (z : E) :
    arguments τ T L.toLinearMap (Function.update v i z) =
      Function.update (arguments τ T L.toLinearMap v) (slotOrder τ (.inr i)) (L z) := by
  funext l
  obtain ⟨l,rfl⟩ := (slotOrder τ).surjective l
  cases l with
  | inl l => simp [arguments]
  | inr l =>
    by_cases h : l = i <;> simp [arguments,h]

theorem sum_corrections (A : F [×s]→L[ℝ] ℝ) (v : Fin (s - τ.card) → E)
    (Γ : F → F) (γ : E → E) (k : E → ℝ) (S : E)
    (hn : Γ T = -L S) (ht : ∀ z, Γ (L z) = L (γ z) - k z • T) :
    let V := arguments τ T L.toLinearMap v
    (∑ i, A (Function.update V i (Γ (V i)))) +
      (∑ i, A (Function.update V i (correction τ T L.toLinearMap k S v i))) =
      ∑ l, restrict τ T L A (Function.update v l (γ (v l))) := by
  intro V
  rw [← Finset.sum_add_distrib, ← Equiv.sum_comp (slotOrder τ),Fintype.sum_sum_type]
  have hz : (∑ i : Fin τ.card, (A (Function.update V (slotOrder τ (.inl i))
      (Γ (V (slotOrder τ (.inl i))))) +
      A (Function.update V (slotOrder τ (.inl i))
        (correction τ T L.toLinearMap k S v (slotOrder τ (.inl i)))))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← ContinuousMultilinearMap.map_update_add]
    simp [V,arguments,correction,hn]
    exact A.toMultilinearMap.map_update_zero _ _
  rw [hz,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ContinuousMultilinearMap.map_update_add,restrict_apply,arguments_update]
  simp [V,arguments,correction,ht]

theorem covDeriv_restrict {A : F → F [×s]→L[ℝ] ℝ} {x : E}
    (hA : DifferentiableAt ℝ A (L x))
    (Γ : F → F →L[ℝ] F →L[ℝ] F) (γ : E → E →L[ℝ] E →L[ℝ] E)
    (u : E) (k : E → ℝ) (S : E)
    (hn : Γ (L x) (L u) T = -L S)
    (ht : ∀ z, Γ (L x) (L u) (L z) = L (γ x u z) - k z • T)
    (v : Fin (s - τ.card) → E) :
    let V := arguments τ T L.toLinearMap v
    covDeriv γ (fun y => restrict τ T L (A (L y))) x (Fin.cons u v) =
      covDeriv Γ A (L x) (Fin.cons (L u) V) -
        ∑ i, A (L x) (Function.update V i (correction τ T L.toLinearMap k S v i)) := by
  intro V
  have hd := ((restrict τ T L).hasFDerivAt.comp x
    (hA.hasFDerivAt.comp x L.hasFDerivAt)).fderiv
  rw [covDeriv_apply, covDeriv_apply]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
  rw [← sum_corrections τ T L (A (L x)) v _ _ k S hn ht, ← sub_sub]
  change fderiv ℝ (restrict τ T L ∘ A ∘ L) x u v - _ - _ = _
  rw [hd]
  rfl

open Tensor Atlas

variable [FiniteDimensional ℝ E] {M ι : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ι] [DecidableEq ι] {g : BilinearField 𝓘(ℝ,E) M}

local notation "I" => 𝓘(ℝ,E)

/-- The chart formula on all input vectors, from the component formula
in the preferred basis. Only the germ of the chart field is needed. -/
theorem derivative_chart (b : Basis ι ℝ E) (hg : SmoothMetric I g)
    {B : Field E M 0 s} {A : E → E [×s]→L[ℝ] ℝ} {p : M}
    (hA : DifferentiableAt ℝ A (chartAt E p p))
    (he : ∀ k, inChart b (chartAt E p) B Fin.elim0 k =ᶠ[𝓝 (chartAt E p p)]
      fun y => A y (b ∘ k)) (v : Fin (s+1) → TangentSpace I p) :
    letI := tangent_finite I p
    covariantEquiv _ _ (covariantDerivative b hg B p) v =
      covDeriv (christoffel (coefficients (chartAt E p) g)) A (chartAt E p p)
        (modelDirection E p ∘ v) := by
  letI := tangent_finite I p
  let D := modelDirection E p
  let C := covDeriv (christoffel (coefficients (chartAt E p) g)) A (chartAt E p p)
  let R := C.toMultilinearMap.compLinearMap (fun _ => D.toLinearEquiv.toLinearMap)
  have ht : covariantDerivative b hg B p = (covariantEquiv _ _).symm R := by
    apply (Tensor.components (preferred b p) 0 (s+1)).injective
    funext ⟨i,k⟩
    rw [show i = Fin.elim0 from Subsingleton.elim _ _,covariantDerivative,
      LinearEquiv.apply_symm_apply,components_eq_evaluate,← covariant_apply,
      LinearEquiv.apply_symm_apply]
    have hv : D ∘ (preferred b p ∘ k) = b ∘ k :=
      funext fun _ => D.apply_symm_apply _
    change _ = C (D ∘ (preferred b p ∘ k))
    rw [hv]
    exact (covDeriv_components b (chartAt E p) hA Fin.elim0 k he).symm
  rw [ht,LinearEquiv.apply_symm_apply]
  rfl

end Insertion

end Curvature.DivCurl.MaximalVacuum
