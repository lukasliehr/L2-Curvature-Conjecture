import Curvature.ScalarRegion.Energy.Integrals
import Curvature.ScalarRegion.Energy.Current.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scalar cut slices and volume

Lemma 124.7 (`st:fm187-1:cut-energy`). The closed slice is evaluated
at every time. The weighted integrands are extended by zero before
Fubini, so no regularity of an arbitrary representative outside the
cut is used.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Energy

namespace Cut

variable (R : CutData)

def time (s : R.J) : Cut R := ⟨s.val,s.property,none⟩

theorem time_D (s : R.J) : (time R s).D = R.untilTime s.val := by
  let c := time R s
  haveI : IsEmpty c.Opt := Restrictions.absent (o := c.opt) rfl
  ext p
  exact ⟨fun h => h.1,fun h => ⟨h,fun o => isEmptyElim (α := c.Opt) o⟩⟩

end Cut

namespace CutData

variable (R : CutData) {f : ChartPoint → ℝ}

abbrev pieces (s : ℝ) : Set ChartSpace := {x | (s,x) ∈ R.Ω}

def sliceMeasure (s : ℝ) := (R.μ s).restrict (R.pieces s)
def sliceIntegral (f : ChartPoint → ℝ) (s : ℝ) := ∫ x, f (s,x) ∂R.sliceMeasure s
def bulkMeasure := R.dV.restrict R.Ω
def sliceSize (f : ChartPoint → ℝ) (s : ℝ) := rootSize (R.sliceMeasure s) (fun x => f (s,x))
def supSize (f : ChartPoint → ℝ) := ⨆ s : R.J, R.sliceSize f s.val

theorem pieces_time (s : R.J) : R.pieces s.val = (Cut.time R s).slice := by
  change R.pieces s.val = {x | (s.val,x) ∈ (Cut.time R s).D}
  rw [Cut.time_D]
  ext x
  exact ⟨fun h => ⟨h,le_rfl⟩,fun h => h.1⟩

theorem pieces_inside (s : ℝ) : R.pieces s ⊆ R.B := fun _ h => h.1.1

theorem pieces_compact (s : ℝ) : IsCompact (R.pieces s) := by
  have he : R.pieces s = Prod.snd '' (R.Ω ∩ {p | p.1 = s}) := by
    ext x
    constructor
    · exact fun h => ⟨(s,x),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨t,x⟩,⟨h,rfl⟩,rfl⟩
      exact h
  rw [he]
  exact (R.compact.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem pieces_finite (s : ℝ) : R.μ s (R.pieces s) < ⊤ := by
  by_cases hs : s ∈ R.J
  · rw [R.pieces_time ⟨s,hs⟩]
    exact (Cut.time R ⟨s,hs⟩).finite_top
  · have he : R.pieces s = ∅ := eq_empty_of_forall_notMem fun _ h => hs h.1.2
    rw [he,measure_empty]
    exact ENNReal.zero_lt_top

theorem bulk_mem (hf : ContinuousOn f R.Ω) : Integrable f R.bulkMeasure :=
  integrable_compact_of_measure R.compact R.finite_volume hf

theorem slice_mem (hf : ContinuousOn f R.Ω) (s : ℝ) :
    Integrable (fun x => f (s,x)) (R.sliceMeasure s) :=
  integrable_compact_of_measure (R.pieces_compact s) (R.pieces_finite s)
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => hx))

theorem ae_bulk : ∀ᵐ p ∂R.bulkMeasure, p ∈ R.Ω := ae_restrict_mem R.compact.measurableSet

theorem ae_slice (s : ℝ) : ∀ᵐ x ∂R.sliceMeasure s, (s,x) ∈ R.Ω :=
  ae_restrict_mem (R.pieces_compact s).measurableSet

theorem slice_formula (s : ℝ) (f : ChartPoint → ℝ) :
    R.sliceIntegral f s = ∫ x, R.Ω.indicator (fun p => R.leafDensity p * f p) (s,x) := by
  have hm := (R.pieces_compact s).measurableSet
  have hc : ContinuousOn (fun x => R.leafDensity (s,x)) (R.pieces s) :=
    R.leafDensity_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => hx.1)
  have he : (fun x => R.Ω.indicator (fun p => R.leafDensity p * f p) (s,x)) =
      (R.pieces s).indicator (fun x => R.leafDensity (s,x) * f (s,x)) := rfl
  rw [he,integral_indicator hm,sliceIntegral,sliceMeasure,μ,restrict_withDensity hm,
    Measure.restrict_restrict_of_subset (R.pieces_inside s),
    integral_withDensity_eq_integral_toReal_smul₀
      (hc.aemeasurable hm).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hm fun _ _ =>
    congrArg (· * _) (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

/-- The unweighted space-time product is the ordinary integral of
the slice integrals. -/
theorem slices (hf : ContinuousOn f R.Ω) :
    Integrable (R.sliceIntegral f) volume ∧
    (∫ p in R.Ω, R.leafDensity p * f p) = ∫ s in R.J, R.sliceIntegral f s := by
  have hs : R.Ω ⊆ R.O := fun _ hp => hp.1
  let g := fun p => R.leafDensity p * f p
  have hc : ContinuousOn g R.Ω := (R.leafDensity_continuous.mono hs).mul hf
  have hi : Integrable (R.Ω.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod,integrable_indicator_iff R.compact.measurableSet]
    exact hc.integrableOn_compact R.compact
  have he : R.sliceIntegral f = fun s => ∫ x, R.Ω.indicator g (s,x) :=
    funext fun s => R.slice_formula s f
  refine ⟨by rw [he]; exact hi.integral_prod_left,?_⟩
  have hx : Function.support (R.sliceIntegral f) ⊆ R.J := by
    intro s h
    by_contra hn
    have hz : R.pieces s = ∅ := eq_empty_of_forall_notMem fun _ hx => hn hx.1.2
    exact h (by simp [sliceIntegral,sliceMeasure,hz])
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hn =>
    by_contra fun h => hn (hx h)),he,← integral_prod _ hi,integral_indicator R.compact.measurableSet,
    ← Measure.volume_eq_prod]

theorem bulk_le (F : Frame R) (hf : ContinuousOn f R.Ω) (hn : ∀ p ∈ R.Ω, 0 ≤ f p) :
    (∫ p, f p ∂R.bulkMeasure) ≤ ∫ s in R.J, R.sliceIntegral f s := by
  have hs : R.Ω ⊆ R.O := fun _ hp => hp.1
  have hc := R.smooth_density.smoothOn.continuousOn.mono hs
  have hℓ := R.leafDensity_continuous.mono hs
  have hm := R.compact.measurableSet
  rw [← (R.slices hf).2,bulkMeasure,dV,restrict_withDensity hm,
    Measure.restrict_restrict_of_subset hs,
    integral_withDensity_eq_integral_toReal_smul₀
      (hc.aemeasurable hm).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (∫ p in R.Ω, (ENNReal.ofReal (R.density p)).toReal • f p) =
      ∫ p in R.Ω, R.density p * f p :=
    setIntegral_congr_fun hm fun _ hp =>
      congrArg (· * _) (ENNReal.toReal_ofReal (R.density_pos hp.1).le)
  rw [he]
  refine setIntegral_mono_on ((hc.mul hf).integrableOn_compact R.compact)
    ((hℓ.mul hf).integrableOn_compact R.compact) hm fun p hp => ?_
  rw [R.leaf_factor hp.1]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (F.lapse_le p hp.1)) (hn p hp)

end CutData
end Curvature.ScalarRegion
