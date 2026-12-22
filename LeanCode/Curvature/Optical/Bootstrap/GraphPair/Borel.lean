import Curvature.Optical.Massive.Correction.Differentiation.Path
import Curvature.Optical.Planar.Bands.Time
import Curvature.Optical.Potential.Distribution
import Curvature.Optical.Hodge.Analysis.Time
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Joint representatives for the scalar potential

Step 4 of `st:fd113-1:graph-pair`. Realize a continuous spatial L²
path by a joint Borel function, preserving its class separately at
every time. The interval formula gives the Bochner weak derivative,
which the weak slicing theorem transfers to all open-slab tests.
The resulting equation has exactly the form used by the acceleration
potential.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X time slab openSlab)
open Sobolev (L2Class)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Planar.Bands (extend extend_mem extend_norm)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s : ℝ} {V : Type*} [NormedAddCommGroup V]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem extend_continuousOn {U : Time s → V} (hu : Continuous U) :
    ContinuousOn (extend U) (Icc 0 s) :=
  continuousOn_iff_continuous_restrict.mpr (hu.congr fun t => (extend_mem U t).symm)

theorem extend_memLp {U : Time s → V} (hu : Continuous U) : MemLp (extend U) 2 (time s) :=
  Sobolev.memLp_two_of_continuousOn (extend_continuousOn hu) Subset.rfl isCompact_Icc

private theorem extend_stronglyMeasurable {U : Time s → V} (hu : Continuous U) :
    StronglyMeasurable (extend U) := by
  refine stronglyMeasurable_of_restrict_of_restrict_compl measurableSet_Icc
    (continuousOn_iff_continuous_restrict.mp (extend_continuousOn hu)).stronglyMeasurable ?_
  have he : (Icc 0 s)ᶜ.restrict (extend U) = fun _ => 0 :=
    funext fun t => dif_neg (show (t : ℝ) ∉ Icc 0 s from t.property)
  rw [he]
  exact stronglyMeasurable_const

structure BulkVersion (U : Time s → L2Class 2 V) (u : ℝ × X → V) : Prop where
  continuous : Continuous U
  borel : StronglyMeasurable u
  slices : ∀ t : Time s, ⇑(U t) =ᵐ[volume] fun x => u (t,x)

namespace BulkVersion

variable {U : Time s → L2Class 2 V} {u : ℝ × X → V} (h : BulkVersion U u)

include h

theorem value : Hodge.TimeValue s u (extend U) := by
  refine ⟨extend_continuousOn h.continuous,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [show extend U t = U ⟨t,ht⟩ from extend_mem U ⟨t,ht⟩]
  exact h.slices ⟨t,ht⟩

theorem norm_eq : eLpNorm u 2 (slab s) = eLpNorm U 2 (intervalMeasure s) :=
  (Fourier.ProductL2.norm_eq h.borel (F := extend U)
    (h.value.ae.mono fun _ he => he.symm)).trans (extend_norm 2 U)

theorem mem : MemLp u 2 (slab s) :=
  ⟨h.borel.aestronglyMeasurable,h.norm_eq.trans_lt
    ((extend_norm 2 U).symm.trans_lt (extend_memLp h.continuous).2)⟩

theorem slice_ae : slice volume u =ᵐ[time s] extend U :=
  h.value.ae.mono fun _ he => slice_of_ae he.symm

theorem measurable [MeasurableSpace V] [BorelSpace V] : Measurable u := h.borel.measurable

end BulkVersion

theorem borel_version [SeparableSpace V] [CompleteSpace V]
    {U : Time s → L2Class 2 V} (hu : Continuous U) :
    ∃ u, BulkVersion U u := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) := (Fourier.separable_euclidean_L2 2 ℝ).1
  obtain ⟨u,hm,he⟩ := Fourier.ProductL2.joint (extend_stronglyMeasurable hu)
  refine ⟨u,hu,hm,fun t => ?_⟩
  rw [← extend_mem U t]
  exact (he t).symm

theorem weak_time_path [InnerProductSpace ℝ V] [CompleteSpace V]
    {W D : Time s → V} (hs : 0 < s) (hw : Continuous W) (hd : Continuous D)
    (hw' : ∀ t : Time s, HasDerivWithinAt (extend W) (D t) (Icc 0 s) t) :
    Fourier.TimeSlices.WeakTime 0 s (extend W) (extend D) := by
  refine Massive.Correction.Differentiation.weak_of_increment hs (extend_memLp hd) ?_
  intro a ha b hb
  have hi := uIcc_subset_Icc ha hb
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((extend_continuousOn hw).mono hi) ?_ ((extend_continuousOn hd).mono hi).intervalIntegrable).symm
  intro t ht
  have ht' : t ∈ Ioo 0 s :=
    ⟨(le_min ha.1 hb.1).trans_lt ht.1,ht.2.trans_le (max_le ha.2 hb.2)⟩
  let r : Time s := ⟨t,Ioo_subset_Icc_self ht'⟩
  rw [show extend D t = D r from extend_mem D r]
  exact ((hw' r).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt

theorem BulkVersion.weak_time [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    {W D : Time s → L2Class 2 V} {w d : ℝ × X → V} (hw : BulkVersion W w)
    (hd : BulkVersion D d) (hs : 0 < s)
    (hw' : ∀ t : Time s, HasDerivWithinAt (extend W) (D t) (Icc 0 s) t) :
    Hodge.WeakTime s w d := by
  have h := weak_time_path hs hw.continuous hd.continuous hw'
  have h₁ := hw.mem
  have h₂ := hd.mem
  have ha := hw.slice_ae
  have hb := hd.slice_ae
  rw [slab,Sharp.time_open] at h₁ h₂
  rw [Sharp.time_open] at ha hb
  apply (Fourier.TimeSlices.weak_time_slices h₁ h₂ hw.borel hd.borel).mpr
  intro φ
  exact (integral_congr_ae (ha.mono fun t he => congrArg (deriv φ t • ·) he)).trans
    ((h φ).trans (congrArg Neg.neg
      (integral_congr_ae (hb.symm.mono fun t he => congrArg (φ t • ·) he))))

theorem BulkVersion.add_ae {D E : Time s → L2Class 2 V} {d e f : ℝ × X → V}
    (hd : BulkVersion D d) (he : BulkVersion E e) (hf : AEStronglyMeasurable f (slab s))
    (heq : ∀ t : Time s, ⇑(D t + E t) =ᵐ[volume] fun x => f (t,x)) :
    d + e =ᵐ[slab s] f := by
  have hm := (hd.mem.1.add he.mem.1).sub hf
  have hz : d + e - f =ᵐ[slab s] 0 := by
    apply (eLpNorm_eq_zero_iff hm two_ne_zero).mp
    rw [← Sharp.tx_two hm]
    apply eLpNorm_eq_zero_of_ae_zero
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    let r : Time s := ⟨t,ht⟩
    have h := ((hd.slices r).add (he.slices r)).symm.trans
      ((Lp.coeFn_add _ _).symm.trans (heq r))
    exact eLpNorm_eq_zero_of_ae_zero (h.mono fun _ hx => sub_eq_zero.mpr hx)
  exact hz.mono fun _ h => sub_eq_zero.mp h

theorem borel_equation (hs : 0 < s) {W D E : Time s → L2Class 2 X} {f : ℝ × X → X}
    (hw : Continuous W) (hd : Continuous D) (he : Continuous E)
    (hw' : ∀ t : Time s, HasDerivWithinAt (extend W) (D t) (Icc 0 s) t)
    (hf : AEStronglyMeasurable f (slab s))
    (heq : ∀ t : Time s, ⇑(D t + E t) =ᵐ[volume] fun x => f (t,x)) :
    ∃ w d e, BulkVersion W w ∧ BulkVersion D d ∧ BulkVersion E e ∧ Potential.Data s w d e f := by
  obtain ⟨w,hw₀⟩ := borel_version hw
  obtain ⟨d,hd₀⟩ := borel_version hd
  obtain ⟨e,he₀⟩ := borel_version he
  refine ⟨w,d,e,hw₀,hd₀,he₀,hw₀.mem,hd₀.mem,he₀.mem,hw₀.weak_time hd₀ hs hw',?_⟩
  have hm := hd₀.mem.add he₀.mem
  have ha := hd₀.add_ae he₀ hf heq
  rw [Sharp.slab_open] at hm ha
  exact Sobolev.weakDeriv_nil_iff.mpr
    ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable (by norm_num)),ha⟩

end Curvature.Optical.Bootstrap.GraphPair
