import Curvature.Harmonic.Mixed

/-!
# Locality of mixed convergence

For `st:fd019-2:cutoffs` and `st:fd019-2:atlas`, use one finite cover
of the compact closure for all the ordered derivative arrays. Restriction
and the union estimate need no hypotheses on the overlap of two patches.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Harmonic.Mixed
open LimitNotation
open Sobolev.Morrey (supSize)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O V : Set X} {f : ℕ → X → E} {u : X → E}

theorem empty : Mixed ∅ f u := by
  constructor <;> intro j hj <;> simp [supSize]

theorem mono (h : Mixed O f u) (hs : V ⊆ O) : Mixed V f u := by
  constructor
  · intro j hj
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.sup j hj)
      (fun _ => zero_le) fun _ => ?_
    exact iSup₂_le fun x hx => le_iSup₂_of_le x (hs hx) le_rfl
  · intro j hj
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.two j hj)
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)

omit [NormedSpace ℝ E] in
private theorem l2_union (v : X → E) (O V : Set X) :
    eLpNorm v 2 (volume.restrict (O ∪ V)) ≤
      eLpNorm v 2 (volume.restrict O) + eLpNorm v 2 (volume.restrict V) := by
  have he (U : Set X) : eLpNorm v 2 (volume.restrict U) ^ 2 = ∫⁻ x in U, ‖v x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := volume.restrict U)
      (p := 2) two_ne_zero
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, add_sq, he, he, he]
  exact (lintegral_union_le _ O V).trans (add_le_add (le_add_right le_rfl) le_rfl)

theorem union (h : Mixed O f u) (h' : Mixed V f u) : Mixed (O ∪ V) f u := by
  constructor
  · intro j hj
    have H := (h.sup j hj).add (h'.sup j hj)
    rw [zero_add] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun _ => zero_le) fun n => iSup₂_le fun x hx => ?_
    rcases hx with hx | hx
    · exact le_add_right (le_iSup₂_of_le x hx le_rfl)
    · exact le_add_left (le_iSup₂_of_le x hx le_rfl)
  · intro j hj
    have H := (h.two j hj).add (h'.two j hj)
    rw [zero_add] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun _ => zero_le) fun _ => l2_union _ O V

/-- Each neighbourhood can have its own tail and its own rate. -/
theorem of_local (hk : IsCompact (closure O))
    (h : ∀ x ∈ closure O, ∃ V, IsOpen V ∧ x ∈ V ∧ Mixed V f u) : Mixed O f u := by
  classical
  choose V ho hx hv using fun x : closure O => h x x.property
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover V ho fun x h =>
    mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩
  apply Mixed.mono _ (subset_closure.trans hs)
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa using (empty (f := f) (u := u))
  | insert x s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hv x).union ih

theorem reindex (h : Mixed O f u) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) :
    Mixed O (f ∘ i) u :=
  ⟨fun j hj => (h.sup j hj).comp hi, fun j hj => (h.two j hj).comp hi⟩

/-- A finite initial segment has no bearing on the limits. -/
theorem of_add (N : ℕ) (h : Mixed O (fun n => f (N + n)) u) : Mixed O f u := by
  constructor
  · intro j hj
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa only [Nat.add_comm N] using h.sup j hj
  · intro j hj
    apply (tendsto_add_atTop_iff_nat N).mp
    simpa only [Nat.add_comm N] using h.two j hj

end Curvature.Harmonic.Mixed
