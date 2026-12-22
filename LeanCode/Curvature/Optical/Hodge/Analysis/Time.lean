import Curvature.Optical.Hodge.Sections
import Curvature.Sharp.Setting.Slices.Value

/-!
# Time derivatives and the actual cap value

Definition 76.1 (`st:hodge:setting`), part (6). The distributional
identity only tests inside the open slab. A jointly measurable version
is used in obtaining the continuous L² representative. If the given
components are continuous up to the caps, a subsequence of good slices
recovers their actual values at every time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Hodge
open Sharp (X time slab openSlab time_open slab_open)
open Sobolev (L2Class HasWeakDeriv)
open Fourier.ProductL2 (slice slice_mem coe_slice)

variable {s : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Distributional time differentiation in the parallel component lists. -/
def WeakTime (s : ℝ) (u v : ℝ × X → V) : Prop :=
  HasWeakDeriv volume (openSlab s) [(1,0)] u v

/-- A continuous representative in the fixed Lebesgue space. -/
structure TimeValue (s : ℝ) (u : ℝ × X → V) (w : ℝ → L2Class 2 V) : Prop where
  continuous : ContinuousOn w (Icc 0 s)
  ae : ∀ᵐ t ∂time s, ⇑(w t) =ᵐ[volume] fun x => u (t,x)

variable {u v : ℝ × X → V} {w : ℝ → L2Class 2 V}

omit [NormedSpace ℝ V] in
theorem TimeValue.unique (h : TimeValue s u w) {w' : ℝ → L2Class 2 V}
    (h' : TimeValue s u w') (hs : 0 < s) : EqOn w w' (Icc 0 s) := by
  refine Measure.eqOn_Icc_of_ae_eq volume hs.ne ?_ h.continuous h'.continuous
  filter_upwards [h.ae,h'.ae] with t ht ht' using Lp.ext (ht.trans ht'.symm)

omit [NormedSpace ℝ V] in
theorem TimeValue.congr (h : TimeValue s u w) (he : u =ᵐ[slab s] v) :
    TimeValue s v w := by
  refine ⟨h.continuous,?_⟩
  filter_upwards [h.ae,Measure.ae_ae_of_ae_prod he] with t ht hv using ht.trans hv

theorem WeakTime.timeValue [CompleteSpace V] [SeparableSpace V] (h : WeakTime s u v)
    (hs : 0 < s) (hu : MemLp u 2 (slab s)) (hv : MemLp v 2 (slab s)) :
    ∃ U, TimeValue s u U := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) := (Fourier.separable_euclidean_L2 2 ℝ).1
  have he := hu.1.ae_eq_mk
  have hd := hv.1.ae_eq_mk
  have h₁ : MemLp (hu.1.mk u) 2 ((Fourier.TimeSlices.length 0 s).prod volume) := by
    rw [← time_open]; exact hu.ae_eq he
  have h₂ : MemLp (hv.1.mk v) 2 ((Fourier.TimeSlices.length 0 s).prod volume) := by
    rw [← time_open]; exact hv.ae_eq hd
  have ht : HasWeakDeriv volume (openSlab s) [(1,0)] (hu.1.mk u) (hv.1.mk v) :=
    HasWeakDeriv.congr h (by rw [← slab_open]; exact he) (by rw [← slab_open]; exact hd)
  have hm := hu.1.stronglyMeasurable_mk
  have hn := hv.1.stronglyMeasurable_mk
  have hw := (Fourier.TimeSlices.weak_time_slices h₁ h₂ hm hn).mp ht
  obtain ⟨U,hU⟩ := Fourier.TimeSlices.representative hs
    ((Fourier.ProductL2.mem_slice hm h₁).1.integrable (by norm_num))
    ((Fourier.ProductL2.mem_slice hn h₂).1.integrable (by norm_num)) hw
  refine ⟨U,TimeValue.congr ⟨hU.continuous,?_⟩ he.symm⟩
  rw [time_open]
  filter_upwards [hU.ae,slice_mem hm h₁] with t ha hb
  rw [ha]
  exact coe_slice hb

private theorem good_sequence {P : ℝ → Prop} (hs : 0 < s) (h : ∀ᵐ t ∂time s, P t)
    {t : ℝ} (ht : t ∈ Icc 0 s) :
    ∃ z : ℕ → ℝ, (∀ n, z n ∈ Icc 0 s ∧ P (z n)) ∧ Tendsto z atTop (𝓝 t) := by
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict h)
  let A := {t | t ∈ Icc 0 s ∧ P t}
  have hi : Ioo 0 s ⊆ closure A := by
    intro x hx
    refine mem_closure_iff.mpr fun U hU hux => ?_
    obtain ⟨y,⟨hy,hI⟩,hp⟩ := hd.inter_open_nonempty (U ∩ Ioo 0 s) (hU.inter isOpen_Ioo)
      ⟨x,hux,hx⟩
    exact ⟨y,hy,Ioo_subset_Icc_self hI,hp (Ioo_subset_Icc_self hI)⟩
  have hc : Icc 0 s ⊆ closure A :=
    (closure_Ioo hs.ne).symm.subset.trans (closure_minimal hi isClosed_closure)
  exact mem_closure_iff_seq_limit.mp (hc ht)

omit [NormedSpace ℝ V] in
theorem TimeValue.classical (h : TimeValue s u w) (hs : 0 < s)
    (hu : ContinuousOn u (Icc 0 s ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    ⇑(w t) =ᵐ[volume] fun x => u (t,x) := by
  obtain ⟨z,hz,hlim⟩ := good_sequence hs h.ae ht
  have hm : Tendsto z atTop (𝓝[Icc 0 s] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,.of_forall fun n => (hz n).1⟩
  have hw : Tendsto (w ∘ z) atTop (𝓝 (w t)) := (h.continuous t ht).tendsto.comp hm
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  filter_upwards [hk',ae_all_iff.mpr fun n => (hz (k n)).2] with x hx he
  have hcx : ContinuousOn (fun r => u (r,x)) (Icc 0 s) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr => ⟨hr,trivial⟩
  have htx := (hcx t ht).tendsto.comp (hm.comp hk.tendsto_atTop)
  exact tendsto_nhds_unique hx (htx.congr (fun n => (he n).symm))

end Curvature.Optical.Hodge
