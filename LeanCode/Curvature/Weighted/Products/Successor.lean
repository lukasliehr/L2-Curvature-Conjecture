import Curvature.Weighted.Products.Basic

/-!
# Reconstructing a weighted derivative order

A value at weight δ and all first partials of order s at weight δ−1
give an order s+1 certificate. Each multi-index is controlled through
one predecessor, without a change of weight or a multiplicity factor
on that individual entry.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace Curvature.Weighted
open Sobolev Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {s : ℕ} {f g : X → E} {G : Fin 3 → X → E} {δ : ℝ} {M : ℝ≥0∞}

theorem MemWeighted.add_bound (hf : MemWeighted Ω s δ f) (hg : MemWeighted Ω s δ g) :
    MemWeighted Ω s δ (f + g) ∧
      weightedNorm Ω s δ (f + g) ≤ weightedNorm Ω s δ f + weightedNorm Ω s δ g := by
  let u := hf.toHs ℝ
  let v := hg.toHs ℝ
  have he : Hs.repr (u + v) =ᵐ[vol Ω] f + g :=
    (Hs.repr_add u v).trans ((hf.repr_toHs ℝ).add (hg.repr_toHs ℝ))
  have hs := (Hs.mem (u + v)).congr he
  refine ⟨hs, ?_⟩
  rw [← ENNReal.toReal_le_toReal hs.2.ne (ENNReal.add_ne_top.mpr ⟨hf.2.ne, hg.2.ne⟩),
    ENNReal.toReal_add hf.2.ne hg.2.ne, ← (Hs.localSobolev _).norm_congr he,
    ← Hs.norm_eq, ← hf.norm_toHs ℝ, ← hg.norm_toHs ℝ]
  exact norm_add_le _ _

theorem MemWeighted.add (hf : MemWeighted Ω s δ f) (hg : MemWeighted Ω s δ g) :
    MemWeighted Ω s δ (f + g) := (hf.add_bound hg).1

omit [CompleteSpace E] in
private theorem next_partial (hd : ∀ i, HasWeakDeriv volume Ω [axis i] f (G i))
    (hG : ∀ i, MemWeighted Ω s (δ - 1) (G i)) (i : Fin 3)
    {a : Index} (ha : degree a ≤ s) :
    HasWeakPartial Ω (a + unitIndex i) f (derivative Ω a (G i)) :=
  ((hd i).append ((hG i).1.partial ha)).perm
    ((coordinateDirections_step a i).trans List.perm_append_comm).symm

theorem of_weighted_gradient (hf : MemL2Weight Ω δ f)
    (hd : ∀ i, HasWeakDeriv volume Ω [axis i] f (G i))
    (hG : ∀ i, MemWeighted Ω s (δ - 1) (G i))
    (hb : weightedNorm Ω 0 δ f ≤ M) (hD : ∀ i, weightedNorm Ω s (δ - 1) (G i) ≤ M) :
    MemWeighted Ω (s + 1) δ f ∧ weightedNorm Ω (s + 1) δ f ≤ jetCount (s + 1) * M := by
  have h (a : Index) (ha : degree a ≤ s + 1) :
      LocalL2 Ω (derivative Ω a f) ∧ HasWeakPartial Ω a f (derivative Ω a f) ∧
      eLpNorm (weightedPartial Ω δ a f) 2 (vol Ω) < ⊤ ∧
      eLpNorm (weightedPartial Ω δ a f) 2 (vol Ω) ≤ M := by
    induction a using index_induction with
    | base =>
      have he := partial_le_weightedNorm (s := 0) (α := 0) f δ Ω (by simp)
      exact ⟨hf.1.partial_local (by simp), hf.1.partial (by simp), he.trans_lt hf.2, he.trans hb⟩
    | step a i _ =>
      rw [degree_step] at ha
      have ha' := Nat.le_of_succ_le_succ ha
      have hw := next_partial hd hG i ha'
      have he := derivative_unique hw
      have hw' : weightedPartial Ω δ (a + unitIndex i) f =ᵐ[vol Ω]
          weightedPartial Ω (δ - 1) a (G i) := by
        filter_upwards [he] with x hx
        rw [weightedPartial, weightedPartial, hx, factor_step]
      have hv := (eLpNorm_congr_ae (p := 2) hw').trans_le ((hG i).partial_le ha')
      exact ⟨((hG i).1.partial_local ha').congr he.symm, derivative_spec hw,
        hv.trans_lt (hG i).2, hv.trans (hD i)⟩
  refine ⟨⟨⟨hf.1.localL2, ?_⟩, weightedNorm_finite_iff.mpr fun a =>
    (h a.val (mem_indices.mp a.property)).2.2.1⟩,
      weightedNorm_le_of_partials fun a => (h a.val (mem_indices.mp a.property)).2.2.2⟩
  intro a
  obtain ⟨hl, hw, _⟩ := h a.val (mem_indices.mp a.property)
  exact ⟨_, hl, hw⟩

end Curvature.Weighted
