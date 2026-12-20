import Curvature.Extension.Ball.Density.Approximation
import Curvature.Weighted.WeakCalculus.Partial

/-!
# Comparing Cartesian and ordered norms on open sets

The mixed second derivatives occupy distinct ordered slots. Permutation
of weak derivatives identifies their representatives almost everywhere.
This gives direct comparisons between the finite sums of component norms
and the norms of the two Hilbert tuples.
-/

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (Domain d)} {p : ℝ≥0∞}
    {f : Domain d → E} {G : Domain d → Gradient d E} {T : Domain d → Hessian d E}
    {U : MultiIndex d → Domain d → E}

/-- The sum of the Lᵖ sizes of the ordered arrays through order `k ≤ 2`. -/
def orderedSize (Ω : Opens (Domain d)) (k : ℕ) (p : ℝ≥0∞) (f : Domain d → E)
    (G : Domain d → Gradient d E) (T : Domain d → Hessian d E) : ℝ≥0∞ :=
  let μ := volume.restrict (Ω : Set (Domain d))
  eLpNorm f p μ + (if 1 ≤ k then eLpNorm G p μ else 0) +
    if 2 ≤ k then eLpNorm T p μ else 0

def cartesianSize (Ω : Opens (Domain d)) (k : ℕ) (p : ℝ≥0∞)
    (U : MultiIndex d → Domain d → E) : ℝ≥0∞ :=
  ∑ α ∈ indices d k, eLpNorm (U α) p (volume.restrict (Ω : Set (Domain d)))

variable [NormedSpace ℝ E]

/-- Unused arrays may always be taken zero. -/
structure OrderedData (Ω : Opens (Domain d)) (k : ℕ) (p : ℝ≥0∞) (f : Domain d → E)
    (G : Domain d → Gradient d E) (T : Domain d → Hessian d E) : Prop where
  value : MemLp f p (volume.restrict (Ω : Set (Domain d)))
  first : MemLp G p (volume.restrict (Ω : Set (Domain d)))
  second : MemLp T p (volume.restrict (Ω : Set (Domain d)))
  gradient : 1 ≤ k → HasWeakGradient Ω f G
  hessian : 2 ≤ k → ∀ i j, HasWeakDeriv volume Ω [axis i, axis j] f (fun x ↦ T x i j)

def CartesianData (Ω : Opens (Domain d)) (k : ℕ) (p : ℝ≥0∞) (f : Domain d → E)
    (U : MultiIndex d → Domain d → E) : Prop :=
  ∀ α ∈ indices d k, HasWeakPartial Ω α f (U α) ∧
    MemLp (U α) p (volume.restrict (Ω : Set (Domain d)))

theorem CartesianData.word (h : CartesianData Ω k p f U) (l : List (Fin d)) (hl : l.length ≤ k) :
    HasWeakDeriv volume Ω (l.map axis) f (U (multiplicity l)) ∧
    MemLp (U (multiplicity l)) p (volume.restrict (Ω : Set (Domain d))) ∧
    eLpNorm (U (multiplicity l)) p (volume.restrict (Ω : Set (Domain d))) ≤
      cartesianSize Ω k p U := by
  have ha : multiplicity l ∈ indices d k := by
    rw [mem_indices, ← coordinateDirections_length, ← (coordinateDirections_perm l).length_eq,
      List.length_map]
    exact hl
  obtain ⟨hw,hm⟩ := h _ ha
  exact ⟨HasWeakDeriv.perm hw (coordinateDirections_perm l).symm, hm,
    Finset.single_le_sum (f := fun α ↦ eLpNorm (U α) p (volume.restrict (Ω : Set (Domain d))))
      (fun _ _ ↦ zero_le) ha⟩

private theorem axes_of_index (α : MultiIndex d) :
    ∃ l : List (Fin d), l.map axis = coordinateDirections α ∧ l.length = ∑ j, α j := by
  let l := (List.finRange d).flatMap fun j ↦ List.replicate (α j) j
  have he : l.map axis = coordinateDirections α := by
    simp [l, List.map_flatMap, coordinateDirections, axis]
  exact ⟨l,he, by rw [← coordinateDirections_length, ← he, List.length_map]⟩

theorem OrderedData.partial (h : OrderedData Ω k p f G T) (hk : k ≤ 2) (hp : 1 ≤ p)
    {α : MultiIndex d} (ha : α ∈ indices d k) :
    ∃ v, HasWeakPartial Ω α f v ∧ MemLp v p (volume.restrict (Ω : Set (Domain d))) ∧
      eLpNorm v p (volume.restrict (Ω : Set (Domain d))) ≤ orderedSize Ω k p f G T := by
  obtain ⟨l,he,hl⟩ := axes_of_index α
  have hn := hl.trans_le (mem_indices.mp ha)
  simp only [HasWeakPartial, ← he]
  unfold orderedSize
  dsimp only
  match l with
  | [] =>
    have hh := h.value.locallyIntegrable hp
    have hu : LocallyIntegrableOn f Ω :=
      (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hK hc ↦ by
        have hi := hh.integrableOn_isCompact hc
        unfold IntegrableOn at hi
        rwa [Measure.restrict_restrict_of_subset hK] at hi
    exact ⟨_, HasWeakDeriv.refl hu, h.value, le_add_right (le_add_right le_rfl)⟩
  | [i] =>
    have hi : 1 ≤ k := hn
    rw [if_pos hi]
    refine ⟨_, (h.gradient hi).2 i, h.first.eval_piLp i, ?_⟩
    exact (eLpNorm_mono fun x ↦ PiLp.norm_apply_le (G x) i).trans
      (le_add_right (le_add_left le_rfl))
  | [i,j] =>
    have hi : 2 ≤ k := hn
    rw [if_pos hi]
    refine ⟨_, h.hessian hi i j, (h.second.eval_piLp i).eval_piLp j, ?_⟩
    exact (eLpNorm_mono fun x ↦ (PiLp.norm_apply_le (T x i) j).trans
      (PiLp.norm_apply_le (T x) i)).trans (le_add_left le_rfl)
  | _::_::_::_ => simp at hn; omega

theorem OrderedData.cartesian (h : OrderedData Ω k p f G T) (hk : k ≤ 2) (hp : 1 ≤ p) :
    ∃ U, CartesianData Ω k p f U := by
  classical
  choose v hv using fun α ha ↦ h.partial hk hp (α := α) ha
  refine ⟨fun α ↦ if hα : α ∈ indices d k then v α hα else 0, fun α ha ↦ ?_⟩
  dsimp only
  rw [dif_pos ha]
  exact ⟨(hv α ha).1, (hv α ha).2.1⟩

variable [CompleteSpace E]

theorem CartesianData.ordered (h : CartesianData Ω k p f U) :
    ∃ G T, OrderedData Ω k p f G T := by
  classical
  let G := fun x ↦ WithLp.toLp 2 (fun i ↦ U (multiplicity [i]) x)
  let T := fun x ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (fun j ↦ U (multiplicity [i,j]) x)
  obtain ⟨hw,hm,_⟩ := h.word [] (by simp)
  have he := (weakDeriv_nil_iff.mp hw).2
  refine ⟨if 1 ≤ k then G else 0, if 2 ≤ k then T else 0, hm.ae_eq he.symm, ?_, ?_, ?_, ?_⟩
  · split
    · rename_i h₁
      exact memLp_piLp_iff.mpr fun i ↦ (h.word [i] h₁).2.1
    · exact MemLp.zero
  · split
    · rename_i h₂
      exact memLp_piLp_iff.mpr fun i ↦ memLp_piLp_iff.mpr fun j ↦ (h.word [i,j] h₂).2.1
    · exact MemLp.zero
  · intro h₁
    rw [if_pos h₁]
    exact ⟨hw.source,fun i ↦ (h.word [i] h₁).1⟩
  · intro h₂ i j
    rw [if_pos h₂]
    exact (h.word [i,j] h₂).1

theorem ordered_iff_cartesian (hk : k ≤ 2) (hp : 1 ≤ p) :
    (∃ G T, OrderedData Ω k p f G T) ↔ ∃ U, CartesianData Ω k p f U :=
  ⟨fun ⟨_,_,h⟩ ↦ h.cartesian hk hp, fun ⟨_,h⟩ ↦ h.ordered⟩

theorem cartesian_le_ordered (h : OrderedData Ω k p f G T) (hu : CartesianData Ω k p f U)
    (hk : k ≤ 2) (hp : 1 ≤ p) :
    cartesianSize Ω k p U ≤ (indices d k).card * orderedSize Ω k p f G T := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α ha ↦ ?_
  obtain ⟨v,hv,_,hb⟩ := h.partial hk hp ha
  rw [eLpNorm_congr_ae (HasWeakDeriv.unique (hu α ha).1 hv)]
  exact hb

theorem ordered_le_cartesian (h : OrderedData Ω k p f G T) (hu : CartesianData Ω k p f U)
    (hp : 1 ≤ p) :
    orderedSize Ω k p f G T ≤ (1 + d + (d : ℝ≥0∞) ^ 2) * cartesianSize Ω k p U := by
  let μ := volume.restrict (Ω : Set (Domain d))
  let C := cartesianSize Ω k p U
  have hv : eLpNorm f p μ ≤ C := by
    obtain ⟨hw,_,hb⟩ := hu.word [] (by simp)
    exact (eLpNorm_congr_ae (weakDeriv_nil_iff.mp hw).2).le.trans hb
  have h₁ : (if 1 ≤ k then eLpNorm G p μ else 0) ≤ d * C := by
    split
    · rename_i h₁
      apply (eLpNorm_gradient_le_sum hp (fun i ↦ (h.first.eval_piLp i).1)).trans
      calc
        _ ≤ ∑ _ : Fin d, C := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨hw,_,hb⟩ := hu.word [i] h₁
          exact (eLpNorm_congr_ae ((h.gradient h₁).2 i |>.unique hw)).le.trans hb
        _ = _ := by simp [nsmul_eq_mul]
    · exact zero_le
  have h₂ : (if 2 ≤ k then eLpNorm T p μ else 0) ≤ (d : ℝ≥0∞) ^ 2 * C := by
    split
    · rename_i h₂
      apply (eLpNorm_gradient_le_sum hp (fun i ↦ (h.second.eval_piLp i).1)).trans
      calc
        _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, C := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          apply (eLpNorm_gradient_le_sum hp (fun j ↦ ((h.second.eval_piLp i).eval_piLp j).1)).trans
          refine Finset.sum_le_sum fun j _ ↦ ?_
          obtain ⟨hw,_,hb⟩ := hu.word [i,j] h₂
          exact (eLpNorm_congr_ae ((h.hessian h₂ i j).unique hw)).le.trans hb
        _ = _ := by simp [nsmul_eq_mul, sq, mul_assoc]
    · exact zero_le
  rw [add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add hv h₁) h₂

end Curvature.Extension.Ball.Density
