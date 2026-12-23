import Curvature.Recovery.CapProducts.Factors
import Curvature.Recovery.CapWords.Expansion

/-!
# Finiteness of the intrinsic sizes on a cap

The first conclusion of Proposition `st:a25-cap-data:restart`. By the memberships (c) of the cap
setting every entry of `d^p A` and `d^p 𝐑` is in `L²` with its first two ordered derivatives, so it
is bounded by the Sobolev inequality for scalar entries. A product with one factor in `L²` and all
others in `L^∞` is in `L²`. No quantitative bound on the ordered sizes is used.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapWords

open CapProducts
open Connection (Setting)
open Conversion (component)
open Harmonic (X volumeMeasure)
open LeafHessian (length_continuous second_continuous)

/-- A product of functions with one factor in `L²` and the others in `L^∞`. -/
theorem prod_memLp {N : Type*} [MeasurableSpace N] {μ : Measure N} {l : ℕ} (hl : 1 ≤ l)
    {u : Fin l → N → ℝ} (h₂ : ∀ a, MemLp (u a) 2 μ) (h : ∀ a, MemLp (u a) ⊤ μ) :
    MemLp (fun x => ∏ a, u a x) 2 μ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hp := MemLp.prod' (s := Finset.univ) (f := u) (μ := μ)
    (p := Fin.append (fun _ : Fin 1 => 2) fun _ : Fin n => ⊤) fun a _ => by
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · rw [Fin.append_left]
        exact h₂ _
      · rw [Fin.append_right]
        exact h _
  simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,ENNReal.inv_top,
    Finset.sum_const_zero,add_zero,Finset.univ_unique,Finset.sum_singleton,inv_inv] using hp

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH : ℝ}

/-- An entry of an array whose jets are in `L²` is in `L²` and bounded. -/
theorem entry_memLp (h : CapSetting P B η L CS CH) (s : P.J) {κ : Type*} [Fintype κ]
    {U : M → κ → ℝ} (hU : SmoothArray I U) (hf : ∀ q, P.slab.leaves.slice 2 (jet C q U) s < ⊤)
    {q : ℕ} {z : X → ℝ} (hz : z ∈ entries 𝓘(ℝ,X) (capFrame P s) q fun x => U (P.leaf s x)) :
    MemLp z 2 (P.slab.leaves.measure s) ∧ MemLp z ⊤ (P.slab.leaves.measure s) := by
  obtain ⟨hs,h₀,h₁,h₂⟩ := entry_norms hU hz
  have hm : MemLp z 2 (volumeMeasure (C.spatial (P.slab.level s))) :=
    ⟨hs.continuous.aestronglyMeasurable,(h₀ 2).trans_lt (hf q)⟩
  have hd := (h₁ 2).trans_lt (hf (q + 1))
  have hd₂ := (h₂ 2).trans_lt (hf (q + 2))
  refine ⟨hm,hs.continuous.aestronglyMeasurable,?_⟩
  refine ((leaf_word_bounds (h.scalar s) (zero_le_one.trans h.one_le_S) hs
    ⟨2,by norm_num,by norm_num,hm⟩
    ⟨(length_continuous (C.spatial (P.slab.level s)) hs).aestronglyMeasurable,hd⟩).2.2
      ⟨(second_continuous _ (C.spatial (P.slab.level s)) hs).aestronglyMeasurable,hd₂⟩).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨hd,ENNReal.mul_lt_top (by norm_num) hd₂⟩)

/-- Every product of entries of `d^p A` and `d^p 𝐑` is in `L²` on a cap. -/
theorem capTerms_memLp (h : CapSetting P B η L CS CH) (s : P.J) (i : ℕ) :
    ∀ F ∈ capTerms P s i, MemLp F 2 (P.slab.leaves.measure s) := by
  rintro F ⟨l,hl,y,u,hu,-,-,rfl⟩
  have hf (a : Fin l) : MemLp (u a) 2 (P.slab.leaves.measure s) ∧
      MemLp (u a) ⊤ (P.slab.leaves.measure s) := by
    have ha := hu a
    rw [Factor.family] at ha
    split_ifs at ha
    · exact entry_memLp h s (curvature_smooth C) (fun q => (h.finite q s).1) ha
    · exact entry_memLp h s (spaceArray_smooth C) (fun q => (h.finite q s).2.1) ha
  exact prod_memLp hl (fun a => (hf a).1) fun a => (hf a).2

theorem combo_memLp {N : Type*} [MeasurableSpace N] {μ : Measure N} {T : Set (N → ℝ)} {k : ℝ}
    {F : N → ℝ} (h : Combo T k F) (hT : ∀ u ∈ T, MemLp u 2 μ) : MemLp F 2 μ := by
  obtain ⟨n,c,u,hu,-,rfl⟩ := h
  exact memLp_finsetSum' _ fun a _ => (hT _ (hu a)).const_smul (c a)

/-- **Proposition** `st:a25-cap-data:restart`, the first conclusion. All intrinsic sizes `D_j(s)`
are finite on every cap, without a bound on the ordered sizes. -/
theorem geometricSize_lt_top (h : CapSetting P B η L CS CH) (s : P.J) (j : ℕ) :
    P.slab.geometricSize η j s < ⊤ := by
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ((C.spatial (P.slab.level s)).intrinsicSize_lt_top_iff _).mpr fun i _ => ⟨?_,?_⟩⟩
  · refine (tensorL2_le_components C (P.slab.level s) _ fun V =>
      (Coarea.scalar_contMDiff (ricci_jet_smooth s i V)).continuous).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun V _ =>
      (combo_memLp (ricci_expansion i V) (capTerms_memLp h s i)).2
  · refine (tensorL2_le_components C (P.slab.level s) _ fun V =>
      (Coarea.scalar_contMDiff (second_jet_smooth s (i + 1) V)).continuous).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun V _ =>
      (combo_memLp (second_expansion i V) (capTerms_memLp h s i)).2

end Curvature.Recovery.CapWords
