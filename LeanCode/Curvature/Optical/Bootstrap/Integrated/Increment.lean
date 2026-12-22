import Curvature.Optical.Bootstrap.Integrated.Primitive
import Curvature.Optical.ClosedData.Values
import Curvature.Optical.Hodge.Analysis.Time
import Curvature.Optical.Lapse.Interval

/-!
# Recovering a smooth increment from distributional sums

Spatial null sets are removed before the upper integration time
is chosen. The identity consequently holds on the same rays for
all times, including both caps, also for an empty sum.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Integrated

open Sharp (X Cutoff xt time slab Q majorant primitive openSlab)
open Planar.Euclidean (Output)
open Sobolev (HasWeakDeriv hasWeakDeriv_of_contDiffOn)

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℝ × X → E}

local notation "D" => ClosedData.cylinder 0 s X

def dt (s : ℝ) (u : ℝ × X → E) (z : ℝ × X) :=
  fderivWithin ℝ u (ClosedData.cylinder 0 s X) z (1,0)

omit [CompleteSpace E] in
theorem dt_weak (hu : ContDiffOn ℝ ∞ u D) : Hodge.WeakTime s u (dt s u) := by
  letI : (volume : Measure (ℝ × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hsub : (openSlab s : Set _) ⊆ D := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hh : ContDiffOn ℝ 1 u (openSlab s) := (hu.mono hsub).of_le (by simp)
  refine HasWeakDeriv.congr (hasWeakDeriv_of_contDiffOn hh (1,0)) EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (openSlab s).isOpen.measurableSet] with z hz
  rw [dt,fderivWithin_of_mem_nhds (mem_of_superset ((openSlab s).isOpen.mem_nhds hz) hsub)]

theorem classical (hs : 0 < s) (hu : ContDiffOn ℝ ∞ u D) (x : X) {t : ℝ}
    (ht : t ∈ Icc 0 s) :
    u (t,x) - u (0,x) = ∫ r in Icc 0 t, dt s u (r,x) := by
  have hd : ContinuousOn (dt s u) D :=
    ((hu.fderivWithin (ClosedData.unique hs) (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := ((1:ℝ),(0:X))))).continuousOn
  have huv := hu.continuousOn.comp (f := fun r => (r,x))
    (continuousOn_id.prodMk continuousOn_const) (s := Icc 0 s) (fun _ hr => ClosedData.mem hr)
  have hdv := hd.comp (f := fun r => (r,x))
    (continuousOn_id.prodMk continuousOn_const) (s := Icc 0 s) (fun _ hr => ClosedData.mem hr)
  exact (Lapse.interval_ftc huv hdv (fun r hr =>
    (ClosedData.time_derivative (hu.differentiableOn (by simp) (r,x)
      (ClosedData.mem (Ioo_subset_Icc_self hr)))).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)) le_rfl ht.1 ht.2).2

theorem increment {ι : Type*} [Fintype ι] (hs : 0 < s) (hu : ContDiffOn ℝ ∞ u D)
    {F : ι → ℝ × X → E} (hF : ∀ i, ∀ᵐ x ∂volume, Integrable (fun t => F i (t,x)) (time s))
    (hw : Hodge.WeakTime s u (∑ i, F i)) :
    ∀ᵐ x ∂volume, ∀ t ∈ Icc 0 s,
      (∑ i, primitive s (F i) (t,x)) = u (t,x) - u (0,x) := by
  have he : (∑ i, F i) =ᵐ[slab s] dt s u := by
    rw [Sharp.slab_open]
    exact HasWeakDeriv.unique hw (dt_weak hu)
  filter_upwards [Sharp.ae_rays he,ae_all_iff.mpr hF] with x hx hi
  intro t ht
  have hm (i) : majorant s (F i) x < ⊤ := hasFiniteIntegral_iff_enorm.mp (hi i).2
  rw [classical hs hu x ht]
  simp_rw [Sharp.primitive_eq_volume ht (hm _)]
  have hg (i) : IntegrableOn (fun r => F i (r,x)) (Icc 0 t) volume :=
    (hi i).mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht.2))
  rw [← integral_finsetSum _ (fun i _ => hg i)]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono_set (volume : Measure ℝ)
    (Icc_subset_Icc le_rfl ht.2)) hx] with r hr
  simpa only [Finset.sum_apply] using hr

end Curvature.Optical.Bootstrap.Integrated
