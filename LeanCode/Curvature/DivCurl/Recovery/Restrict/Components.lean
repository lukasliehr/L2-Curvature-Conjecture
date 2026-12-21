import Curvature.DivCurl.Recovery.Slots

/-!
# Reading a mixed tuple in a spatial basis

For `st:a21-intrinsic-recovery:bounds`, extract the normal positions
and the tuple of free spatial indices from any ambient component.
The basis need not be orthonormal. This allows differentiation in a
frame parallel to first order at a single point.
-/

open Module Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Tensor.WeightedContractions

variable {s : ℕ}

def slotNormals (w : Fin s → Slot) : Finset (Fin s) := Finset.univ.filter fun i => w i = 0

def freeIndices (w : Fin s → Slot) : Fin (s - (slotNormals w).card) → Spatial :=
  fun i => Fin.cons (α := fun _ => Spatial) 0 id (w (slotOrder (slotNormals w) (.inr i)))

theorem slotEmbedding_free (w : Fin s → Slot) :
    slotEmbedding (slotNormals w) (freeIndices w) = w := by
  funext k
  obtain ⟨i,rfl⟩ := (slotOrder (slotNormals w)).surjective k
  cases i with
  | inl i =>
    have h : slotOrder (slotNormals w) (.inl i) ∈ slotNormals w :=
      (slotNormals w).orderEmbOfFin_mem rfl i
    exact (show slotEmbedding (slotNormals w) (freeIndices w)
      (slotOrder (slotNormals w) (.inl i)) = 0 by simp [slotEmbedding]).trans
        (Finset.mem_filter.mp h).2.symm
  | inr i =>
    have h : slotOrder (slotNormals w) (.inr i) ∈ (slotNormals w)ᶜ :=
      (slotNormals w)ᶜ.orderEmbOfFin_mem (spatial_card _) i
    have hn : w (slotOrder (slotNormals w) (.inr i)) ≠ 0 :=
      fun he => Finset.mem_compl.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    simp only [slotEmbedding,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,
      Sum.elim_inr,Function.comp_apply,freeIndices]
    generalize w (slotOrder (slotNormals w) (.inr i)) = l at hn ⊢
    cases l using Fin.cases with
    | zero => exact (hn rfl).elim
    | succ l => simp

theorem slot_arguments {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : W) (L : V →ₗ[ℝ] W)
    (e : Spatial → V) (τ : Finset (Fin s)) (v : Fin (s-τ.card) → Spatial) :
    arguments τ T L (e ∘ v) =
      Fin.cons (α := fun _ => W) T (fun i => L (e i)) ∘ slotEmbedding τ v := by
  funext k
  obtain ⟨i,rfl⟩ := (slotOrder τ).surjective k
  cases i <;> simp [arguments,slotEmbedding]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

local notation "I" => 𝓘(ℝ,E)

theorem restricted_component (a : ℕ) {p : M} (e : Basis Spatial ℝ (TangentSpace I p))
    (w : Fin (4+a) → Slot) :
    letI := tangent_finite J (j p)
    Tensor.components e 0 _ (h.U a (slotNormals w) p) (Fin.elim0,freeIndices w) =
      Tensor.covariantEquiv _ _ (h.W a p)
        (Fin.cons (α := fun _ => TangentSpace J (j p)) (T p)
          (fun i => mfderiv I J j p (e i)) ∘ w) := by
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  rw [U,temporal_components,slot_arguments,slotEmbedding_free]
  rfl

end Curvature.DivCurl.MaximalVacuum
