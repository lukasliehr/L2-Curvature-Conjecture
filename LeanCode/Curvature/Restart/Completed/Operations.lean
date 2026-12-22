import Curvature.Restart.Completed.WeakLength

/-!
# Operations on local H¹ functions

For `st:fm160-1:weak-calculus`. Bounded linear maps, sums and multiplication by functions that
are smooth on the open set act on `H¹_loc` with the expected derivatives. A covector is in
`H¹_loc` exactly when its coordinate entries are.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Restart.Completed

open Sobolev

variable {d : ℕ} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {O : Opens (Domain d)} {f f' : Domain d → E}
    {A A' : Domain d → Domain d →L[ℝ] E}

theorem LocalH1.postcomp [CompleteSpace E] [CompleteSpace G] (h : LocalH1 O f A) (T : E →L[ℝ] G) :
    LocalH1 O (fun x => T (f x)) fun x => T.comp (A x) where
  value K hK hk := T.comp_memLp' (h.value K hK hk)
  first K hK hk := (ContinuousLinearMap.compL ℝ (Domain d) E G T).comp_memLp' (h.first K hK hk)
  weak i := HasWeakDeriv.postcomp (h.weak i) T

theorem LocalH1.add (h : LocalH1 O f A) (h' : LocalH1 O f' A') :
    LocalH1 O (fun x => f x + f' x) fun x => A x + A' x where
  value K hK hk := (h.value K hK hk).add (h'.value K hK hk)
  first K hK hk := (h.first K hK hk).add (h'.first K hK hk)
  weak i := HasWeakDeriv.add (h.weak i) (h'.weak i)

theorem LocalH1.zero : LocalH1 O (fun _ => (0 : E)) fun _ => 0 where
  value _ _ _ := MemLp.zero
  first _ _ _ := MemLp.zero
  weak i := by
    refine ⟨locallyIntegrableOn_const _,locallyIntegrableOn_const _,fun φ => ?_⟩
    simp

theorem LocalH1.sum {ι : Type*} (s : Finset ι) {u : ι → Domain d → E}
    {B : ι → Domain d → Domain d →L[ℝ] E} (h : ∀ i ∈ s, LocalH1 O (u i) (B i)) :
    LocalH1 O (fun x => ∑ i ∈ s, u i x) fun x => ∑ i ∈ s, B i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocalH1.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem localSquare_smul {η : Domain d → ℝ} (h : LocalSquare O f) (hη : ContinuousOn η O) :
    LocalSquare O fun x => η x • f x := by
  intro K hK hk
  obtain ⟨C,-,hb⟩ := exists_bound hk (hη.mono hK)
  refine ((h K hK hk).norm.const_mul C).mono' (((hη.mono hK).aestronglyMeasurable
    hk.measurableSet).smul (h K hK hk).1) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)

/-- The weak product rule with a factor which is smooth on the open set. -/
theorem LocalH1.smul (h : LocalH1 O f A) {η : Domain d → ℝ} (hη : ContDiffOn ℝ ∞ η O) :
    LocalH1 O (fun x => η x • f x) fun x => η x • A x + (fderiv ℝ η x).smulRight (f x) := by
  have hd (i : Fin d) : ContinuousOn (fun x => fderiv ℝ η x (axis i)) O :=
    (hη.continuousOn_fderiv_of_isOpen O.isOpen (by simp)).clm_apply continuousOn_const
  refine ⟨localSquare_smul h.value hη.continuousOn,localSquare_of_apply fun i K hK hk => ?_,
    fun i => HasWeakDeriv.mul_cutoff (h.weak i) hη⟩
  exact (localSquare_smul (localSquare_apply h.first (axis i)) hη.continuousOn K hK hk).add
    (localSquare_smul h.value (hd i) K hK hk)

section Entries

variable {U : Domain d → Domain d →L[ℝ] G} {P : Domain d → Domain d →L[ℝ] Domain d →L[ℝ] G}

theorem exists_flip (d : ℕ) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ∃ T : Fin d → (Domain d →L[ℝ] G) →L[ℝ] G, ∀ i, ∀ L : Domain d →L[ℝ] G, T i L = L (axis i) :=
  ⟨fun i => ContinuousLinearMap.apply ℝ G (axis i),fun _ _ => rfl⟩

/-- A covector is locally in `H¹` if and only if its entries are. -/
theorem localH1_entries [CompleteSpace G] : LocalH1 O U P ↔
    ∀ j, LocalH1 O (fun x => U x (axis j)) fun x => (P x).flip (axis j) := by
  obtain ⟨T,hT⟩ := exists_flip d G
  obtain ⟨R,hR⟩ := exists_reconstruct d G
  constructor
  · intro h j
    refine (h.postcomp (T j)).congr (.of_forall fun x => hT j (U x)) (.of_forall fun x => ?_)
    ext v
    exact hT j (P x v)
  · intro h
    refine (LocalH1.sum Finset.univ fun j _ => (h j).postcomp (R j)).congr
      (.of_forall fun x => hR (U x)) (.of_forall fun x => ?_)
    ext1 v
    refine Eq.trans ?_ (hR (P x v))
    rw [sum_apply]
    rfl

end Entries

end Curvature.Restart.Completed
