import Curvature.Bel.Phase.PatchIntegral
import Curvature.Bel.Phase.Measure

/-!
# Countable assembly of optical patches

Lemma 19.39 (`st:fd021-1:phase`). Use the same disjoint sets on
the ambient level and on every spatial slice. The chart side and
lapse weights are inserted after this nonnegative integral identity.
-/

open Function Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

variable {R : OpticalChart} (P : Phase R) (v : ℝ)

theorem restrict_sigma {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] (L : Cuts.Level n V)
    {U : Set V} (hu : MeasurableSet U) (hs : L.Z ⊆ U) : L.σ.restrict U = L.σ := by
  rw [Cuts.Level.σ,Measure.restrict_map measurable_subtype_coe hu,
    show (Subtype.val : L.Z → V) ⁻¹' U = univ by exact eq_univ_of_forall (fun p => hs p.2),
    Measure.restrict_univ]

/-- Difference-coordinate coarea, before the metric density is inserted. -/
theorem coarea_sigma
    (hd : ∀ (C : Patch P v) t y, (t,y) ∈ C.Y →
      (C.spatialParam t).density y = C.ambientParam.density (split (t,y)))
    {f : ChartPoint → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun t => ∫⁻ x, f (t,x) ∂(P.spatial t v).σ) ∧
    (∫⁻ p, f p ∂(P.ambient v).σ) = ∫⁻ t, ∫⁻ x, f (t,x) ∂(P.spatial t v).σ := by
  let U (C : Patch P v) := C.e.target
  let B := ⋃ C, U C
  have hb : IsOpen B := isOpen_iUnion (fun C => C.e.open_target)
  have hc : (P.ambient v).Z ⊆ B := fun _ hx => mem_iUnion.mpr (P.patch_at v hx)
  let V (t : ℝ) (A : Set ChartPoint) := (fun x : ChartSpace => (t,x)) ⁻¹' A
  have hm (t : ℝ) : Measurable (fun x : ChartSpace => (t,x)) := measurable_const.prodMk measurable_id
  have hs (t) : (P.spatial t v).Z ⊆ V t B := fun x hx => hc (show (t,x) ∈ (P.ambient v).Z from hx)
  let G (A : Set ChartPoint) (t : ℝ) := ∫⁻ x in V t A, f (t,x) ∂(P.spatial t v).σ
  have he (t : ℝ) : (∫⁻ x, f (t,x) ∂(P.spatial t v).σ) = G B t := by
    unfold G
    rw [restrict_sigma _ ((hm t) hb.measurableSet) (hs t)]
  simp_rw [he]
  rw [← restrict_sigma (P.ambient v) hb.measurableSet hc]
  obtain ⟨A,hA,hcover⟩ := isOpen_iUnion_countable U (fun C => C.e.open_target)
  by_cases hn : A.Nonempty
  · obtain ⟨k,rfl⟩ := hA.exists_eq_range hn
    let W (j : ℕ) := U (k j)
    let D := disjointed W
    have hu : ⋃ j, D j = B := iUnion_disjointed.trans (by simpa [B,W] using hcover)
    have hmD (j : ℕ) : MeasurableSet (D j) :=
      MeasurableSet.disjointed (fun i => (k i).e.open_target.measurableSet) j
    have hg (j : ℕ) : Measurable (G (D j)) ∧
        (∫⁻ p in D j, f p ∂(P.ambient v).σ) = ∫⁻ t, G (D j) t := by
      have hh := (k j).local_coarea (hd _) (hf.indicator (hmD j))
      have heq (t) : (∫⁻ x in V t (U (k j)), (D j).indicator f (t,x) ∂(P.spatial t v).σ) =
          G (D j) t := by
        have hi : (fun x : ChartSpace => (D j).indicator f (t,x)) =
            (V t (D j)).indicator (fun x => f (t,x)) := rfl
        rw [hi,lintegral_indicator ((hm t) (hmD j)),Measure.restrict_restrict_of_subset
          (preimage_mono (disjointed_subset W j))]
      dsimp only at hh
      rw [funext heq,lintegral_indicator (hmD j),
        Measure.restrict_restrict_of_subset (disjointed_subset W j)] at hh
      exact hh
    have hsum : G B = fun t => ∑' j, G (D j) t := by
      funext t
      have hd' : Pairwise (Disjoint on fun j => V t (D j)) :=
        fun _ _ h => (disjoint_disjointed W h).preimage _
      unfold G V
      rw [← hu,preimage_iUnion]
      exact lintegral_iUnion (fun i => hm t (hmD i)) hd' _
    rw [hsum]
    refine ⟨Measurable.tsum (fun i => (hg i).1),?_⟩
    rw [← hu,lintegral_iUnion hmD (disjoint_disjointed W),
      lintegral_tsum (fun i => (hg i).1.aemeasurable)]
    exact tsum_congr fun j => (hg j).2
  · have hh : B = ∅ := by simpa [B,not_nonempty_iff_eq_empty.mp hn] using hcover.symm
    simp [hh,G,V]

end Curvature.Bel.Phase
