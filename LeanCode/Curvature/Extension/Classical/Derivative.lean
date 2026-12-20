import Curvature.Extension.Classical.Space
import Curvature.Weighted.Products.Basic

/-!
# Norm-one bounds for first derivatives

Definition 42.2, `st:classical-extension:coupled`. An embedding of slots
implements a first derivative without duplicating any input summand.
The result holds for the ordered and the multi-index conventions.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted Mixed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : Layout (s + 1) ι} {M : Layout s κ}

def prepend (i : Spatial) (σ : Word s) : Word (s + 1) :=
  ⟨σ.1.succ, Fin.cons i σ.2⟩

theorem prepend_injective (i : Spatial) : Function.Injective (prepend (s := s) i) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  have he : a.succ = b.succ := congrArg Sigma.fst h
  have h' := Fin.succ_injective _ he
  subst b
  have h'' : Fin.cons i u = (Fin.cons i v : Fin (a.val + 1) → Spatial) := by
    exact eq_of_heq (Sigma.mk.inj h).2
  refine congrArg (Sigma.mk a) (funext fun j => ?_)
  simpa using congrFun h'' j.succ

theorem prepend_index (i : Spatial) (σ : Word s) :
    (toIndex (prepend i σ)).val = (toIndex σ).val + unitIndex i := by
  funext j
  change (List.ofFn (Fin.cons i σ.2 : Fin (σ.1.val + 1) → Spatial)).count j =
    (List.ofFn σ.2).count j + unitIndex i j
  rw [List.ofFn_succ]
  by_cases h : i = j
  · subst j; simp [unitIndex]
  · simp [unitIndex, h, Ne.symm h]

def stepIndex (i : Spatial) (α : JetIndex s) : JetIndex (s + 1) :=
  ⟨α.val + unitIndex i, mem_indices.mpr (by
    rw [degree_step]
    exact Nat.add_le_add_right (mem_indices.mp α.property) _)⟩

theorem stepIndex_injective (i : Spatial) :
    Function.Injective (stepIndex (s := s) i) :=
  fun _ _ he => Subtype.ext (add_right_cancel (congrArg Subtype.val he))

theorem multiplier_step (ν : ℝ) (α : Weighted.Index) (i : Spatial) :
    multiplier (ν - 1) α = multiplier ν (α + unitIndex i) := by
  funext x
  unfold multiplier exponent
  rw [degree_step, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem Mem.first_derivative {u : X → E} (h : Mem ⊤ (s + 1) ν u) (i : Spatial) :
    Mem ⊤ s (ν - 1) (derivative ⊤ (unitIndex i) u) :=
  mem_iff.mpr ((mem_iff.mp h).first_derivative i)

/-- The selected lower-order class. -/
def first (M : Layout s κ) (i : Spatial) (u : Space L E ν) : Space M E (ν - 1) :=
  (u.mem.first_derivative i).toSpace M

theorem first_repr (M : Layout s κ) (i : Spatial) (u : Space L E ν) :
    (first M i u).repr =ᵐ[vol ⊤] derivative ⊤ (unitIndex i) u.repr :=
  (u.mem.first_derivative i).repr_toSpace M

variable {i : Spatial} (e : κ ↪ ι)
    (he : ∀ a, (L.idx (e a)).val = (M.idx a).val + unitIndex i)

include he in
theorem first_entry (u : Space L E ν) (a : κ) : (first M i u).val a = u.val (e a) := by
  apply Lp.ext
  have hd := derivative_unique (u.mem.1.first_partial i (mem_indices.mp (M.idx a).property))
  refine ((first M i u).entry_ae a).trans
    ((term_congr (first M i u).mem.1 (first_repr M i u) (ν - 1) (M.idx a)).trans ?_)
  refine EventuallyEq.trans ?_ (u.entry_ae (e a)).symm
  filter_upwards [hd] with x hx
  rw [term, term, hx, multiplier_step, he]

include he in
theorem norm_first_le (u : Space L E ν) : ‖first M i u‖ ≤ ‖u‖ := by
  change ‖(first M i u).val‖ ≤ ‖u.val‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp_rw [first_entry e he]
  exact (Finset.sum_map Finset.univ e (fun j => ‖u.val j‖ ^ 2)).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)

include he in
def firstCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ν : ℝ) : Space L E ν →L[ℝ] Space M E (ν - 1) := by
  let A : Space L E ν →ₗ[ℝ] Space M E (ν - 1) :=
    { toFun := first M i
      map_add' := by
        intro u v
        refine Subtype.ext (PiLp.ext fun a => ?_)
        change (first M i (u + v)).val a = (first M i u).val a + (first M i v).val a
        simp only [first_entry e he]
        rfl
      map_smul' := by
        intro c u
        refine Subtype.ext (PiLp.ext fun a => ?_)
        change (first M i (c • u)).val a = c • (first M i u).val a
        simp only [first_entry e he]
        rfl }
  exact A.mkContinuous 1 fun u => (norm_first_le e he u).trans_eq (one_mul _).symm

def orderedDerivative (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : ℕ) (ν : ℝ) (i : Spatial) : Ordered E (s + 1) ν →L[ℝ] Ordered E s (ν - 1) :=
  firstCLM (L := orderedLayout _) (M := orderedLayout _) (i := i)
    ⟨prepend i, prepend_injective i⟩ (prepend_index i) E ν

def cartesianDerivative (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : ℕ) (ν : ℝ) (i : Spatial) : Cartesian E (s + 1) ν →L[ℝ] Cartesian E s (ν - 1) :=
  firstCLM (L := multiLayout _) (M := multiLayout _) (i := i)
    ⟨stepIndex i, stepIndex_injective i⟩ (fun _ => rfl) E ν

theorem norm_orderedDerivative (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : ℕ) (ν : ℝ) (i : Spatial) : ‖orderedDerivative E s ν i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (norm_first_le (L := orderedLayout _) (M := orderedLayout _) (i := i)
      ⟨prepend i, prepend_injective i⟩ (prepend_index i) u).trans_eq (one_mul _).symm

theorem norm_cartesianDerivative (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : ℕ) (ν : ℝ) (i : Spatial) : ‖cartesianDerivative E s ν i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (norm_first_le (L := multiLayout _) (M := multiLayout _) (i := i)
      ⟨stepIndex i, stepIndex_injective i⟩ (fun _ => rfl) u).trans_eq (one_mul _).symm

end Curvature.Extension.Classical
