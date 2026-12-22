import Curvature.Exterior.GreenLapse.Abstract.Basic
import Curvature.Green.Conventions.Volume
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# From localized Green pairings to a pointwise bound

For `st:fd094-1:green-lapse` a strict violation persists on an open
neighbourhood where the two cutoff identities still hold. The source
is a normalized indicator there. Only its patch needs finite volume.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Green
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests)
open Green (Source UnitSource)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {χ θ : tests M} {x : M} {B : ℝ} {w : M → ℝ}
local notation "μ" => volumeMeasure hg

/-- Every neighbourhood contains a compact neighbourhood of positive
finite volume. Its normalized indicator defines an actual L⁶ᐟ⁵ class. -/
theorem local_unit_source {P : M → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ q : Source hg, UnitSource q ∧ ∀ᵐ y ∂μ, q y ≠ 0 → P y := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace X M
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties _).1
  obtain ⟨O,hO,ho,hx⟩ := mem_nhds_iff.mp hp
  obtain ⟨K,hK,hi,hKO⟩ := exists_compact_between isCompact_singleton ho
    (singleton_subset_iff.mpr hx)
  have hpos : 0 < μ K :=
    ((Green.volume_properties hg).2.2.2.1 (interior K) isOpen_interior
      ⟨x,hi (mem_singleton x)⟩).trans_le (measure_mono interior_subset)
  have hfin : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hr : 0 < (μ).real K := ENNReal.toReal_pos hpos.ne' hfin
  let c := ((μ).real K)⁻¹
  let f := K.indicator (fun _ => c)
  have hf : MemLp f (6/5) μ := memLp_indicator_const _ hK.measurableSet c (.inr hfin)
  let q : Source hg := hf.toLp f
  have he : ⇑q =ᵐ[μ] f := hf.coeFn_toLp
  refine ⟨q,⟨?_,?_,?_⟩,?_⟩
  · filter_upwards [he] with y hy
    rw [hy]
    exact indicator_nonneg (fun _ _ => (inv_pos.mpr hr).le) _
  · have hi : Integrable f μ :=
      (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hfin)
    exact hi.congr he.symm
  · rw [integral_congr_ae he,show f = _ from rfl,integral_indicator_const c hK.measurableSet,
      smul_eq_mul]
    exact mul_inv_cancel₀ hr.ne'
  · filter_upwards [he] with y hy hn
    refine hO (hKO ?_)
    by_contra h
    exact hn (hy.trans (indicator_of_notMem h _))

private theorem upper_of_averages (hw : Continuous w) (hm : MemLp w 6 μ)
    (hc : ∀ᶠ y in 𝓝 x, χ.val y = 1 ∧ θ.val y = 0)
    (h : ∀ q : Source hg, UnitSource q → (∀ᵐ y ∂μ, χ.val y * q y = q y) →
      (∀ᵐ y ∂μ, θ.val y * q y = 0) → (∫ y, q y * w y ∂μ) ≤ B) :
    w x ≤ B := by
  by_contra! hlt
  obtain ⟨b,hb,hx⟩ := exists_between hlt
  obtain ⟨q,hq,hnear⟩ := local_unit_source (hg := hg)
    (hc.and (hw.continuousAt.eventually (lt_mem_nhds hx)))
  have hp : ∀ᵐ y ∂μ, χ.val y * q y = q y ∧ θ.val y * q y = 0 ∧ q y * b ≤ q y * w y := by
    filter_upwards [hnear,hq.nonnegative] with y hy hn
    by_cases hz : q y = 0
    · simp [hz]
    obtain ⟨⟨hχ,hθ⟩,hby⟩ := hy hz
    exact ⟨by rw [hχ,one_mul], by rw [hθ,zero_mul], mul_le_mul_of_nonneg_left hby.le hn⟩
  have hi : Integrable (fun y => q y * w y) μ := (Lp.memLp q).integrable_mul hm
  have hle := integral_mono_ae (hq.integrable.mul_const b) hi (hp.mono fun _ hy => hy.2.2)
  rw [integral_mul_const,hq.mass,one_mul] at hle
  exact hb.not_ge (hle.trans (h q hq (hp.mono fun _ hy => hy.1) (hp.mono fun _ hy => hy.2.1)))

theorem of_averages (hw : Continuous w) (hm : MemLp w 6 μ)
    (hc : ∀ᶠ y in 𝓝 x, χ.val y = 1 ∧ θ.val y = 0)
    (h : ∀ q : Source hg, UnitSource q → (∀ᵐ y ∂μ, χ.val y * q y = q y) →
      (∀ᵐ y ∂μ, θ.val y * q y = 0) → 0 ≤ (∫ y, q y * w y ∂μ) ∧ (∫ y, q y * w y ∂μ) ≤ B) :
    0 ≤ w x ∧ w x ≤ B := by
  refine ⟨?_,upper_of_averages hw hm hc (fun q hq hχ hθ => (h q hq hχ hθ).2)⟩
  have hn : (-w) x ≤ 0 := by
    refine upper_of_averages hw.neg hm.neg hc ?_
    intro q hq hχ hθ
    simpa only [Pi.neg_apply,mul_neg,integral_neg,neg_nonpos] using (h q hq hχ hθ).1
  exact neg_nonpos.mp hn

end Curvature.Exterior.GreenLapse
