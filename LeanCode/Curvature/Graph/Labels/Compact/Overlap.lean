import Curvature.Graph.Labels.Compact.Pieces

/-!
# Restriction to compact subsets of arbitrary smooth charts

In `st:fd030-3:labels` intersect the compact set with each closed
partition support before changing coordinates. On the complement
all weak derivatives of this summand vanish. This works also
when a support does not meet the compact set.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels.Compact

open Weighted (LocalSobolev derivative hessian degree JetIndex Region vol)
open Weighted.Elliptic (CoreAtlas LocalScalar target transition)
open Sobolev (axis)


local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    {δ : ℝ} (A : CoreAtlas Y) {c : OpenPartialHomeomorph Y X} {K : Set X}

theorem overlap (q : A.Index) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (hc : c ∈ maximalAtlas I ∞ Y) (hk : IsCompact K) (hs : K ⊆ c.target) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u}, A.MemX δ u → ∀ α : JetIndex 2,
      eLpNorm (derivative (target c) α.val ((A.ζ q * u) ∘ c.symm)) 4 (volume.restrict K)
        ≤ C * A.xNorm δ u := by
  let P := c.symm.trans (A.chart q)
  let F := K ∩ c.symm ⁻¹' tsupport (A.ζ q)
  have hF : IsCompact F := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
    have hh := ((isClosed_tsupport (A.ζ q)).preimage (c.continuousOn_symm.mono hs).restrict).isCompact
    rw [show F = _ from (Subtype.image_preimage_coe K _).symm]
    exact hh.image continuous_subtype_val
  have hP : F ⊆ P.source := fun _ hx => ⟨hs hx.1,A.support_source q hx.2⟩
  have hi : ContDiffOn ℝ 1 P.symm P.target := (transition (A.atlas q) hc).of_le (by simp)
  obtain ⟨C,hC⟩ := pull_ae hF hP (transition hc (A.atlas q)) hi
  obtain ⟨B,hB,hb⟩ := compact_pull_bound (E := ℝ) hi hF hP 4
  obtain ⟨D,hD,hh⟩ := piece_length A hd (compact_image hF hP).1
  refine ⟨ENNReal.ofReal C * (B*D),ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hB) hD),fun {u} hu α => ?_⟩
  let f := A.scalarPiece u q
  let g := (A.ζ q * u) ∘ c.symm
  have hα := Weighted.mem_indices.mp α.property
  have hl := local_term A hu.1.1 q hc
  have hc' : src P ≤ target c := inter_subset_left
  have he : g =ᵐ[vol (src P)] f ∘ P := by
    filter_upwards [ae_restrict_mem P.open_source.measurableSet] with x hx
    change A.ζ q (c.symm x) * u (c.symm x) = A.scalarPiece u q (A.chart q (c.symm x))
    have ht : c.symm x ∈ (A.chart q).source := hx.2
    rw [A.scalarPiece_on q _ ((A.chart q).map_source ht),(A.chart q).left_inv ht]
  have hw := (hl.derivative_restrict hc' hα).symm.trans
    ((hl.restrict hc').derivative_congr he α)
  let V : Region := ⟨c.target ∩ c.symm ⁻¹' (tsupport (A.ζ q))ᶜ,
    c.isOpen_inter_preimage_symm (isClosed_tsupport _).isOpen_compl⟩
  have h₀ : g =ᵐ[vol V] 0 := by
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
    exact mul_eq_zero_of_left (notMem_tsupport_iff_eventuallyEq.mp hx.2).eq_of_nhds _
  have hz := hl.vanish (V := V) inter_subset_left h₀ hα
  have he' : derivative (target c) α.val g =ᵐ[volume.restrict K]
      F.indicator (derivative (src P) α.val (f ∘ P)) := by
    filter_upwards [ae_restrict_mem hk.measurableSet,
      ae_restrict_of_ae ((ae_restrict_iff' P.open_source.measurableSet).mp hw),
      ae_restrict_of_ae ((ae_restrict_iff' V.isOpen.measurableSet).mp hz)] with x hx hw' hz'
    by_cases h : x ∈ F
    · rw [indicator_of_mem h]
      exact hw' (hP h)
    · rw [indicator_of_notMem h]
      exact hz' ⟨hs hx,fun hy => h ⟨hx,hy⟩⟩
  rw [eLpNorm_congr_ae he',eLpNorm_indicator_eq_eLpNorm_restrict hF.measurableSet,
    Measure.restrict_restrict hF.measurableSet,inter_eq_left.mpr (show F ⊆ K from inter_subset_left)]
  obtain ⟨hm,hd'⟩ := hh hu q
  rw [mul_assoc,mul_assoc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hC (A.scalarPiece_local hu.1.1 q) α) 4).trans
    (mul_le_mul_right ((hb hm).2.trans (mul_le_mul_right hd' _)) _)

theorem compact_derivative (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (hc : c ∈ maximalAtlas I ∞ Y) (hk : IsCompact K) (hs : K ⊆ c.target) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u}, A.MemX δ u → ∀ α : JetIndex 2,
      eLpNorm (derivative (target c) α.val (u ∘ c.symm)) 4 (volume.restrict K)
        ≤ C * A.xNorm δ u := by
  choose C hC h using fun q => overlap A q hd hc hk hs
  refine ⟨∑ q, C q,ENNReal.sum_lt_top.mpr fun q _ => hC q,fun {u} hu α => ?_⟩
  let g := fun q => (A.ζ q * u) ∘ c.symm
  let F := fun q => derivative (target c) α.val (g q)
  have hl (q) := local_term A hu.1.1 q hc
  have hw := Sobolev.HasWeakDeriv.finset_sum (u := g) (w := F)
    Finset.univ (fun q _ => (hl q).weak α)
  have he : (fun x => ∑ q, g q x) = u ∘ c.symm := by
    funext x
    simp only [g,Function.comp_apply,Pi.mul_apply,← Finset.sum_mul,A.partition,one_mul]
  rw [he] at hw
  have hh : derivative (target c) α.val (u ∘ c.symm) =ᵐ[vol (target c)] ∑ q, F q := by
    simp only [← Finset.sum_apply] at hw
    exact Weighted.derivative_unique hw
  have hm (q) (_ : q ∈ Finset.univ) : AEStronglyMeasurable (F q) (volume.restrict K) :=
    ((hl q).derivative_local α _ hs hk).1
  rw [eLpNorm_congr_ae (hh.filter_mono (ae_mono (Measure.restrict_mono_set _ hs))),
    Finset.sum_mul]
  exact (eLpNorm_sum_le hm (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans (Finset.sum_le_sum
    fun q _ => h q hu α)

end Curvature.Graph.Labels.Compact
