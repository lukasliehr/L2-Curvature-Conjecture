import Curvature.Weighted.Products
import Curvature.Weighted.Conventions

/-!
# First weak differentials as Euclidean arrays

For `st:fd005-1:metric-gradients`, the weak gradient of the first ordered
array is exactly the second ordered array up to the canonical reindexing.
Keep the full multi-indices after differentiating, to retain the sharp
multiplicity constant.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted

open Sobolev Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {u : X → E} {δ : ℝ} {α : Index}

theorem multiplicity_one (σ : StringIndex 1) : multiplicity σ = unitIndex (σ 0) := by
  funext j
  by_cases h : σ 0 = j
  · subst j
    simp [multiplicity,List.ofFn_succ,unitIndex]
  · simp [multiplicity,List.ofFn_succ,unitIndex,h,Ne.symm h]

theorem multiplicity_cons {n : ℕ} (i : Fin 3) (σ : StringIndex n) :
    multiplicity (Fin.cons (α := fun _ => Fin 3) i σ) = unitIndex i + multiplicity σ := by
  funext j
  by_cases h : i = j
  · subst j
    simp [multiplicity,List.ofFn_succ,unitIndex,add_comm]
  · simp [multiplicity,List.ofFn_succ,unitIndex,h,Ne.symm h]

def orderedFirstPartial (Ω : Region) (α : Index) (u : X → E) (x : X) :
    PiLp 2 (fun _ : StringIndex 1 => E) :=
  WithLp.toLp 2 fun σ => derivative Ω (α + unitIndex (σ 0)) u x

variable [CompleteSpace E]

theorem LocalSobolev.ordered_local (hu : LocalSobolev Ω s u) {j : ℕ} (hj : j ≤ s) :
    LocalL2 Ω (ordered Ω j u) := by
  intro K hK hk
  apply memLp_piLp_iff.mpr
  intro σ
  exact hu.partial_local (α := multiplicity σ) ((degree_multiplicity σ).trans_le hj) K hK hk

theorem LocalSobolev.ordered_first_partial (hu : LocalSobolev Ω (s+1) u)
    (hα : degree α ≤ s) :
    LocalL2 Ω (orderedFirstPartial Ω α u) ∧
    HasWeakPartial Ω α (ordered Ω 1 u) (orderedFirstPartial Ω α u) := by
  have h₁ := hu.ordered_local (by omega : 1 ≤ s+1)
  have h₂ : LocalL2 Ω (orderedFirstPartial Ω α u) := by
    intro K hK hk
    apply memLp_piLp_iff.mpr
    intro σ
    exact hu.partial_local (α := α + unitIndex (σ 0)) (by rw [degree_step]; omega) K hK hk
  refine ⟨h₂,h₁.locallyIntegrable,h₂.locallyIntegrable,fun φ => ?_⟩
  apply PiLp.ext
  intro σ
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : StringIndex 1 => E) σ
  apply show (∀ v w, L v = L w → v σ = w σ) from fun _ _ he => he
  rw [map_smul,← L.integral_comp_comm (integrable_test_smul h₂.locallyIntegrable _),
    ← L.integral_comp_comm (integrable_test_smul h₁.locallyIntegrable _)]
  simp only [map_smul]
  have hw : HasWeakPartial Ω α (fun x => L (ordered Ω 1 u x))
      (fun x => L (orderedFirstPartial Ω α u x)) := by
    change HasWeakPartial Ω α (derivative Ω (multiplicity σ) u)
      (derivative Ω (α + unitIndex (σ 0)) u)
    rw [multiplicity_one]
    exact hu.first_partial (σ 0) hα
  exact HasWeakDeriv.equation hw φ

theorem LocalSobolev.ordered_one (hu : LocalSobolev Ω (s+1) u) :
    LocalSobolev Ω s (ordered Ω 1 u) :=
  ⟨hu.ordered_local (by omega),fun a => ⟨_,hu.ordered_first_partial (mem_indices.mp a.property)⟩⟩

theorem MemWeighted.ordered_one (hu : MemWeighted Ω (s+1) δ u) :
    MemWeighted Ω s (δ-1) (ordered Ω 1 u) := by
  refine ⟨hu.1.ordered_one,weightedNorm_finite_iff.mpr fun a => ?_⟩
  have H := derivative_unique (hu.1.ordered_first_partial (mem_indices.mp a.property)).2
  have hm : MemLp (fun x => factor (δ-1) a.val x • orderedFirstPartial Ω a.val u x) 2
      (vol Ω) := by
    apply memLp_piLp_iff.mpr
    intro σ
    change MemLp (fun x => factor (δ-1) a.val x •
      derivative Ω (a.val + unitIndex (σ 0)) u x) 2 (vol Ω)
    rw [factor_step δ a.val (σ 0)]
    exact hu.partial_mem ⟨_,mem_indices.mpr (by rw [degree_step]
                                                exact Nat.add_le_add_right
                                                  (mem_indices.mp a.property) _)⟩
  apply (eLpNorm_congr_ae (g := fun x => factor (δ-1) a.val x •
    orderedFirstPartial Ω a.val u x) ?_).trans_lt hm.2
  filter_upwards [H] with x hx
  rw [weightedPartial,hx]

theorem LocalSobolev.ordered_two_norm (hu : LocalSobolev Ω 2 u) :
    ∀ᵐ x ∂vol Ω, ‖gradient Ω (ordered Ω 1 u) x‖ = ‖ordered Ω 2 u x‖ := by
  have he (i : Fin 3) := derivative_unique
    (hu.ordered_first_partial (s := 1) (α := unitIndex i) (by simp)).2
  filter_upwards [ae_all_iff.mpr he] with x hx
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let e : (Fin 3 × StringIndex 1) ≃ StringIndex 2 := Fin.consEquiv (fun _ => Fin 3)
  rw [gradient_norm_sq,ordered_norm_sq,← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖derivative Ω (unitIndex i) (ordered Ω 1 u) x‖ ^ 2 = _
  rw [hx,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ‖derivative Ω (unitIndex i + unitIndex (σ 0)) u x‖ ^ 2 =
    ‖derivative Ω (multiplicity (Fin.cons (α := fun _ => Fin 3) i σ)) u x‖ ^ 2
  rw [multiplicity_cons,multiplicity_one]

end Curvature.Weighted
