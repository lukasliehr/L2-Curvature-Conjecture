import Curvature.DivCurl.Recovery.Gauss
import Curvature.Tensor.WeightedContractions.Temporal

/-!
# Spatial and normal slots of an ambient curvature jet

For `st:a21-intrinsic-recovery:bounds` a chosen subset of the slots
is filled with the future normal. Enumerate the free positions in
increasing order, including for the empty set of free positions.
The resulting spatial array is a subarray of the adapted ambient one.
-/

open Filter Module MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

open Tensor.WeightedContractions
local notation "I" => 𝓘(ℝ,E)

def slotEmbedding {s : ℕ} (τ : Finset (Fin s)) :
    (Fin (s - τ.card) → Spatial) ↪ (Fin s → Slot) where
  toFun a i := Sum.elim (fun _ => 0) (Fin.succ ∘ a) ((slotOrder τ).symm i)
  inj' := by
    intro a b he
    funext k
    have hh := congrFun he (slotOrder τ (.inr k))
    simp only [Equiv.symm_apply_apply,Sum.elim_inr,Function.comp_apply,Fin.succ_inj] at hh
    exact hh

def U (a : ℕ) (τ : Finset (Fin (4+a))) (p : M) :
    Tensor (TangentSpace I p) 0 (4+a-τ.card) :=
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  temporal τ (T p) (mfderiv I J j p).toLinearMap (h.W a p)

theorem U_components (a : ℕ) (τ : Finset (Fin (4+a))) (p : M) (b : Frame h.spatial p)
    (v : Fin (4+a-τ.card) → Spatial) :
    Tensor.components b.val 0 _ (h.U a τ p) (Fin.elim0,v) =
      Tensor.components (h.adapted b) 0 _ (h.W a p) (Fin.elim0,slotEmbedding τ v) := by
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  rw [U,temporal_components,Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  apply congrArg (Tensor.covariantEquiv _ _ (h.W a p))
  funext k
  obtain ⟨i,rfl⟩ := (slotOrder τ).surjective k
  cases i with
  | inl i =>
    simp only [arguments,slotEmbedding,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,
      Function.comp_apply,Sum.elim_inl,adapted_zero]
  | inr i =>
    simp only [arguments,slotEmbedding,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,
      Function.comp_apply,Sum.elim_inr,adapted_succ]
    rfl

theorem U_length_le (a : ℕ) (τ : Finset (Fin (4+a))) (p : M) :
    h.spatial.tensorNorm (h.U a τ p) ≤ h.WLength a p := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  apply le_of_sq_le_sq _ (show 0 ≤ h.WLength a p from Real.sqrt_nonneg _)
  rw [tensorNorm_components h.spatial b (h.U a τ),arrayNorm_sq,WLength,
    h.ambient.observerNorm_sq,h.ambient.observerSquared_ortho (h.unit p)
      (h.lorentz b) (h.adapted_zero b)]
  simp only [Tensor.Index,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,
    h.U_components]
  have hi := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map (slotEmbedding τ)))
    (f := fun i => Tensor.components (h.adapted b) 0 _ (h.W a p) (Fin.elim0,i) ^ 2)
    (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_map] at hi
  exact hi

def u (a : ℕ) (p : M) : ℝ := ∑ τ, h.spatial.tensorNorm (h.U a τ p)

theorem u_le (a : ℕ) (p : M) : h.u a p ≤ (2:ℝ)^(4+a) * h.WLength a p := by
  unfold u
  exact (Finset.sum_le_sum (fun τ _ => h.U_length_le a τ p)).trans_eq (by simp)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

theorem u_l2 (a : ℕ) :
    h.spatial.scalarLp b 2 univ (h.u a) ≤ ENNReal.ofReal ((2:ℝ)^(4+a)) * h.WSize b a 2 := by
  rw [WSize,IsRiemannian.scalarLp_univ,IsRiemannian.scalarLp_univ]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
  have hn : 0 ≤ h.u a x := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (show 0 ≤ h.WLength a x from Real.sqrt_nonneg _)]
  exact h.u_le a x

end Curvature.DivCurl.MaximalVacuum
