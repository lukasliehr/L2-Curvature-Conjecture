import Curvature.SpatialCap.MeasurableCuts.Integrals
import Curvature.Analysis.Lorentz.Slices

/-!
# Borel norms on sections of a Borel subset

For `st:fm193-1:measurable-cuts`, take strict superlevels for the
essential supremum and positive rational levels for the weak norm.
The array need be Borel only on the indicated domain.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

namespace BorelFamily

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure X} (h : BorelFamily ν)
    {U : Set ChartPoint} (hU : MeasurableSet U) (hs : U ⊆ slab)
    {f : ChartPoint → E} {q : ℝ≥0∞}

include h hU hs in
private theorem ordinary (hf : Measurable f) (hq : 1 ≤ q) :
    Measurable (fun s => eLpNorm (fun x => f (s,x)) q
      ((ν s).restrict {x | (s,x) ∈ U})) := by
  rcases eq_or_lt_of_le (le_top : q ≤ ⊤) with rfl | hq'
  · apply measurable_of_Ioi
    intro c
    let V := {z | c < ‖f z‖ₑ}
    have hm : MeasurableSet V := measurableSet_lt measurable_const hf.enorm
    have hh := (h.measure hU hs hm) (measurableSet_Ioi (a := 0))
    convert! hh using 1
    ext s
    let μ := (ν s).restrict {x | (s,x) ∈ U}
    let g (x : X) := ‖f (s,x)‖ₑ
    change c < essSup g μ ↔ 0 < μ {x | c < g x}
    constructor
    · intro he
      contrapose! he
      exact essSup_le_of_ae_le c (ae_iff.mpr (by simpa using he))
    · intro he
      by_contra! hle
      have hb : ∀ᵐ x ∂μ, g x ≤ c := (ENNReal.ae_le_essSup g).mono fun _ e => e.trans hle
      exact he.ne' (by simpa using ae_iff.mp hb)
  · simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hq).ne' hq'.ne]
    exact (h.integral hU hs (hf.enorm.pow_const q.toReal)).pow_const _

include h hU hs in
private theorem weak (hf : Measurable f) :
    Measurable (fun s => Lorentz.weak ((ν s).restrict {x | (s,x) ∈ U})
      (fun x => f (s,x)) 3) := by
  apply Lorentz.measurable_weak_slices _ (by norm_num)
  intro a _
  exact h.measure hU hs (measurableSet_lt measurable_const hf.norm)

include h hU hs in
theorem norms (hf : Measurable (U.restrict f)) (hq : 1 ≤ q) :
    Measurable (fun s => eLpNorm (fun x => f (s,x)) q
      ((ν s).restrict {x | (s,x) ∈ U})) ∧
    Measurable (fun s => Lorentz.weak ((ν s).restrict {x | (s,x) ∈ U})
      (fun x => f (s,x)) 3) := by
  have hm := measurable_mask hU hf
  have he (s : ℝ) : ∀ᵐ x ∂(ν s).restrict {x | (s,x) ∈ U}, U.indicator f (s,x) = f (s,x) := by
    have h₁ : MeasurableSet {x | (s,x) ∈ U} := hU.preimage (measurable_const.prodMk measurable_id)
    exact (ae_restrict_mem h₁).mono fun x hx => indicator_of_mem (show (s,x) ∈ U from hx) _
  constructor
  · convert! h.ordinary hU hs hm hq using 1
    exact funext fun s => (eLpNorm_congr_ae (he s)).symm
  · convert! h.weak hU hs hm using 1
    exact funext fun s => (congrFun (Lorentz.weak_congr
      ((he s).mono fun _ hx => congrArg nnnorm hx)) 3).symm

end BorelFamily
end Curvature.SpatialCap
