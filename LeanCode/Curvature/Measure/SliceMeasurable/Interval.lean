import Mathlib.Topology.LocallyClosed
import Mathlib.MeasureTheory.Function.EssSup
import Curvature.Geometry.Time.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Relative time intervals and essential suprema

For `st:fm175-1:slice-measurable`, treat open, closed and half-open
intervals, bounded or unbounded. Only the time supremum assertion
requires at least two times.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace Curvature.SliceMeasurable

def timeMeasure (J : Time.Interval) : Measure J := volume.comap Subtype.val

theorem locallyCompact (J : Time.Interval) : LocallyCompactSpace J := by
  have hf : (closure J.carrier \ J.carrier).Finite := by
    refine (closure J.carrier).finite_sdiff_iUnion_Ioo.subset ?_
    rintro z ⟨hz,hz'⟩
    refine ⟨hz, ?_⟩
    intro h
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp h
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp h
    obtain ⟨u,hu,hu'⟩ := mem_closure_iff_nhds.mp hx (Iio z) (gt_mem_nhds hxy.1)
    obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp hy (Ioi z) (lt_mem_nhds hxy.2)
    exact hz' (J.connected.out hu' hv' ⟨le_of_lt hu,le_of_lt hv⟩)
  exact (isLocallyClosed_iff_isOpen_coborder.mpr hf.isClosed.isOpen_compl).locallyCompactSpace

theorem time_open_pos (J : Time.Interval) [Nontrivial J] : (timeMeasure J).IsOpenPosMeasure := by
  obtain ⟨a,ha,b,hb,hab⟩ := (Set.nontrivial_coe_sort.mp (inferInstance : Nontrivial J)).exists_lt
  have hi : (interior J.carrier).Nonempty :=
    (nonempty_Ioo.mpr hab).mono
      (interior_maximal (Ioo_subset_Icc_self.trans (J.connected.out ha hb)) isOpen_Ioo)
  have he := (convex_iff_ordConnected.mpr J.connected).closure_interior_eq_closure_of_nonempty_interior hi
  constructor
  rintro U hU ⟨x,hx⟩
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  have hc : x.val ∈ closure (interior J.carrier) := he.symm ▸ subset_closure x.property
  have hn := mem_closure_iff_nhds.mp hc V (hV.mem_nhds hx)
  rw [timeMeasure, (MeasurableEmbedding.subtype_coe J.connected.measurableSet).comap_apply]
  refine ((hV.inter isOpen_interior).measure_pos volume hn).trans_le ?_ |>.ne'
  exact measure_mono fun y hy => ⟨⟨y,interior_subset hy.2⟩,hy.1,rfl⟩

theorem essSup_eq_iSup {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    essSup f μ = ⨆ x, f x := by
  refine le_antisymm (essSup_le_of_ae_le _ (.of_forall (le_iSup f))) (iSup_le fun x => ?_)
  by_contra! h
  have hpos := (hf.isOpen_preimage (essSup f μ)).measure_pos μ ⟨x,h⟩
  exact hpos.ne' (measure_mono_null (fun _ hx => not_le.mpr hx) (ae_iff.mp (ENNReal.ae_le_essSup f)))

end Curvature.SliceMeasurable
