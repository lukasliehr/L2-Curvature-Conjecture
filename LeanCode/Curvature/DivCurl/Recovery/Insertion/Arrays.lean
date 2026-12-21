import Curvature.DivCurl.Recovery.Restrict.Components
import Curvature.DivCurl.Recovery.Insertion.Derivative

/-!
# Component bounds for the old-slot corrections

For `st:a21-intrinsic-recovery:bounds`, an included shape vector expands
in the three spatial basis vectors. Changing a spatial argument to a
multiple of the normal requires a single term. All estimates use the
same adapted frame for the underlying jet.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

open Tensor.WeightedContractions

namespace Insertion

theorem entry_le {ι : Type*} [Fintype ι] (A : ι → ℝ) (i : ι) :
    |A i| ≤ arrayNorm A := by
  apply le_of_sq_le_sq _ (arrayNorm_nonneg _)
  rw [sq_abs,arrayNorm_sq]
  exact Finset.single_le_sum (f := fun j => A j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem norm_le {ι : Type*} [Fintype ι] {A : ι → ℝ} {a : ℝ} (ha : ∀ i, |A i| ≤ a) :
    arrayNorm A ≤ Fintype.card ι * a := by
  calc
    _ ≤ ∑ i, |A i| := by
      apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      rw [arrayNorm_sq]
      simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i => |A i|) (fun _ _ => abs_nonneg _)
    _ ≤ _ := (Finset.sum_le_sum (fun i _ => ha i)).trans_eq (by simp)

variable {s : ℕ} (τ : Finset (Fin s)) {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : W) (L : V →ₗ[ℝ] W)
    (b : Basis Spatial ℝ V) (v : Fin (s - τ.card) → Spatial)

theorem correction_bound (A : MultilinearMap ℝ (fun _ : Fin s => W) ℝ)
    (k : V → ℝ) (S : V) {a c : ℝ}
    (hA : ∀ w : Fin s → Slot, |A (Fin.cons (α := fun _ => W) T (fun i => L (b i)) ∘ w)| ≤ a)
    (hk : ∀ l, |k (b l)| ≤ c) (hS : ∀ l, b.repr S l = k (b l)) (i : Fin s) :
    |A (Function.update (arguments τ T L (b ∘ v)) i
      (correction τ T L k S (b ∘ v) i))| ≤ 3 * (c * a) := by
  let V₀ := arguments τ T L (b ∘ v)
  let P := A.toLinearMap V₀ i
  have he (m : Slot) : |P (Fin.cons (α := fun _ => W) T (fun l => L (b l)) m)| ≤ a := by
    change |A (Function.update (arguments τ T L (b ∘ v)) i _)| ≤ _
    rw [slot_arguments,← Function.comp_update]
    exact hA _
  change |P (correction τ T L k S (b ∘ v) i)| ≤ _
  unfold correction
  cases (slotOrder τ).symm i with
  | inl l =>
    change |P (L S)| ≤ _
    rw [← b.sum_repr S]
    simp only [map_sum,map_smul,hS,smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (l : Spatial) : |k (b l) * P (L (b l))| ≤ c * a := by
      rw [abs_mul]
      exact mul_le_mul (hk l) (he l.succ) (abs_nonneg _) ((abs_nonneg _).trans (hk l))
    exact (Finset.sum_le_sum (fun l _ => hb l)).trans_eq (by simp [Spatial])
  | inr l =>
    change |P (k (b (v l)) • T)| ≤ _
    rw [map_smul,smul_eq_mul,abs_mul]
    have hc := (abs_nonneg _).trans (hk (v l))
    have ha := (abs_nonneg _).trans (he 0)
    exact (mul_le_mul (hk (v l)) (he 0) (abs_nonneg _) hc).trans
      (le_mul_of_one_le_left (mul_nonneg hc ha) (by norm_num))

end Insertion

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

theorem kSharp_coord (p : M) (b : Frame h.spatial p) (u : TangentSpace I p) (l : Spatial) :
    b.val.repr (h.kSharp p u) l = h.k p u (b.val l) := by
  rw [← b.property.coord,ContinuousLinearMap.toBilinForm_apply,h.kSharp_lower]

theorem k_component_le {p : M} (b : Frame h.spatial p) (l m : Spatial) :
    |h.k p (b.val l) (b.val m)| ≤ h.kLength p := by
  rw [← h.kBlock_apply b,h.kLength_frame b,blockNorm_eq]
  exact Insertion.entry_le (fun i : Spatial × Spatial => h.kBlock b i.1 i.2) (l,m)

theorem u_nonneg (a : ℕ) (p : M) : 0 ≤ h.u a p :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem U_le_u (a : ℕ) (τ : Finset (Fin (4+a))) (p : M) :
    h.spatial.tensorNorm (h.U a τ p) ≤ h.u a p :=
  Finset.single_le_sum (f := fun l => h.spatial.tensorNorm (h.U a l p))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ τ)

theorem U_component_le (a : ℕ) (τ : Finset (Fin (4+a))) {p : M} (b : Frame h.spatial p)
    (v : Fin (4+a-τ.card) → Spatial) :
    |Tensor.components b.val 0 _ (h.U a τ p) (Fin.elim0,v)| ≤ h.u a p := by
  refine le_trans ?_ (h.U_le_u a τ p)
  rw [tensorNorm_components h.spatial b (h.U a τ)]
  exact Insertion.entry_le _ _

end Curvature.DivCurl.MaximalVacuum
