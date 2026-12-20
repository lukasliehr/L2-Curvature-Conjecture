import Curvature.DivCurl.Assembly.Norms
import Curvature.DivCurl.Components.Current
import Curvature.DivCurl.Vacuum.Regular
import Curvature.Tensor.Derivative.Metric

/-!
# Differentiating the divergence constraint

Corollary 135.9, `lem:divcurl:spacetime`. Raise the derivative slot of
`∇k` and contract it against the first old covector slot. This vanishing
one-form has zero covariant derivative. Parallelism of the inverse metric
then gives the differentiated trace in any orthonormal frame.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl

open Tensor

private def firstTrace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) (A : Tensor V 0 3) : Tensor V 0 1 :=
  contract (0 : Fin 1) (0 : Fin 2) ((lower L (0 : Fin 1) (0 : Fin 3)).symm A)

private theorem firstTrace_component {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u) (b : Basis Spatial ℝ V)
    (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (A : Tensor V 0 3) (l : Spatial) :
    components b 0 1 (firstTrace L A) (Fin.elim0, ![l]) =
      ∑ i, components b 0 3 A (Fin.elim0, ![i,i,l]) := by
  have he : Matrix.of (fun i j => L (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, hb, Matrix.one_apply]
  rw [firstTrace, contract_components]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raise_components _ _ hs, he, inv_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq,
    Fin.insertNth_zero']
  rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)

private theorem derivative_zero {a : BilinearField 𝓘(ℝ, E) M} (ha : SmoothMetric I a)
    (X : TangentField E M) {A : Tensor.Field E M 0 1} (p : M)
    (hA : RegularOn (finBasis ℝ E) ∞ A univ) (hz : ∀ q, A q = 0) :
    covAlong (finBasis ℝ E) ha X A p = 0 := by
  let c := finBasis ℝ E
  apply (components (preferred c p) 0 1).injective
  funext ij
  obtain ⟨i, j⟩ := ij
  rw [map_zero, Pi.zero_apply]
  refine (moving_derivative ha X isOpen_univ (mem_univ p) hA i j).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq ?_)
  filter_upwards [moving_basis c a X isOpen_univ (mem_univ p)] with t ht
  obtain ⟨q, _, B, _, he⟩ := ht
  rw [he, hz, map_zero]
  rfl

namespace MaximalVacuum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

private theorem firstTrace_zero (b : Frame h.spatial p)
    (hdiv : ∀ l, ∑ i, h.dkArray b i i l = 0) :
    firstTrace (h.spatial.flat p) (h.dkTensor p) = 0 := by
  apply (components b.val 0 1).injective
  funext ij
  obtain ⟨i, l⟩ := ij
  have hi : i = Fin.elim0 := funext fun a => Fin.elim0 a
  have hl : l = ![l 0] := funext fun a => by fin_cases a; rfl
  rw [hi, hl, firstTrace_component _ (h.spatial.symm p) b.val (fun i j => b.property i j),
    map_zero, Pi.zero_apply]
  exact hdiv _

private theorem traced_derivative (b : Frame h.spatial p) (i l : Spatial) :
    components b.val 0 1
      (firstTrace (h.spatial.flat p)
        (covAt (finBasis ℝ E) h.spatial.toSmoothMetric h.dkTensor p (b.val i)))
      (Fin.elim0, ![l]) = ∑ m, h.ddkArray b i m m l := by
  rw [firstTrace_component _ (h.spatial.symm p) b.val (fun j k => b.property j k)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← covariantDerivative_insert, insert_basis, h.ddkArray_components]
  rfl

/-- The derivative direction is the first slot of the second derivative.
The trace is taken over the next two slots. -/
theorem derivative_trace_zero (b : Frame h.spatial p)
    (hdiv : ∀ (q : M) (e : Frame h.spatial q) l, ∑ i, h.dkArray e i i l = 0) :
    ∀ j l, ∑ i, h.ddkArray b j i i l = 0 := by
  classical
  intro i l
  let c := finBasis ℝ E
  let X : TangentField E M := Function.update (fun _ => 0) p (b.val i)
  have hX : X p = b.val i := Function.update_self _ _ _
  have hdk : RegularOn c ∞ h.dkTensor univ :=
    smooth_covariantDerivative h.spatial.toSmoothMetric isOpen_univ (h.k_smooth c)
  have hrk := h.spatial.smooth_raiseSlot c (0 : Fin 1) (0 : Fin 3) hdk
  have hc := hrk.contract (0 : Fin 1) (0 : Fin 2)
  have hz : ∀ q, firstTrace (h.spatial.flat q) (h.dkTensor q) = 0 := by
    intro q
    obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim q
    exact h.firstTrace_zero e (hdiv q e)
  have hd := derivative_zero h.spatial.toSmoothMetric X p hc hz
  rw [covAlong_contract h.spatial.toSmoothMetric X isOpen_univ (mem_univ p) hrk,
    covAlong_raiseSlot h.spatial.toSmoothMetric X isOpen_univ (mem_univ p) hdk] at hd
  change firstTrace (h.spatial.flat p) (covAt c h.spatial.toSmoothMetric h.dkTensor p (X p)) =
    0 at hd
  rw [hX] at hd
  rw [← h.traced_derivative b i l, hd, map_zero]
  rfl

end MaximalVacuum
end Curvature.DivCurl
