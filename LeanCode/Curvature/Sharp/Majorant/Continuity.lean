import Curvature.Sharp.Majorant.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Continuity of the ray integral in a finite spatial exponent

The majorant may be infinite on a null set. The extended form of
dominated convergence applies directly at both time endpoints.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {p : ℝ≥0∞} {f : ℝ × X → E}

theorem primitiveLp_continuous [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hf : StronglyMeasurable f) (hh : eLpNorm (majorant T f) p volume < ⊤) :
    ContinuousOn (primitiveLp hf hh) (Icc 0 T) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le Fact.out
  have hp' := ENNReal.toReal_pos hp₀.ne' hp
  let u := fun t x => primitive T f (t,x)
  let m := majorant T f
  have hm : AEStronglyMeasurable m volume := (measurable_majorant T hf).aestronglyMeasurable
  have hv : eLpNorm (m+m) p volume < ⊤ :=
    (eLpNorm_add_le hm hm Fact.out).trans_lt (ENNReal.add_lt_top.mpr ⟨hh,hh⟩)
  intro t ht
  let v (s : ℝ) := u s - u t
  have hc (x) : Tendsto (fun s => ‖v s x‖ₑ ^ p.toReal) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have he : Tendsto (fun s => v s x) (𝓝[Icc 0 T] t) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr (primitive_continuous hf T x t ht)
    simpa only [Function.comp_def,enorm_zero,ENNReal.zero_rpow_of_pos hp'] using
      (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp he.enorm
  have hdom (s : ℝ) (x : X) : ‖v s x‖ₑ ≤ ‖(m+m) x‖ₑ := by
    rw [enorm_eq_self,Pi.add_apply]
    exact enorm_sub_le.trans (add_le_add (primitive_bound T f s x) (primitive_bound T f t x))
  have hz := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume)
    (l := 𝓝[Icc 0 T] t) (F := fun s x => ‖v s x‖ₑ ^ p.toReal) (f := fun _ => 0)
    (fun x => ‖(m+m) x‖ₑ ^ p.toReal)
    (.of_forall fun s => ((primitive_mem hf hh s).sub (primitive_mem hf hh t)).1.enorm.pow_const _)
    (.of_forall fun s => .of_forall fun x => ENNReal.rpow_le_rpow (hdom s x) hp'.le)
    ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀.ne' hp).mp hv).ne (.of_forall hc)
  rw [lintegral_zero] at hz
  have hr := (ENNReal.continuous_rpow_const (y := 1/p.toReal)).continuousAt.tendsto.comp hz
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hr
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u (primitive_mem hf hh) _ (primitive_mem hf hh t)).mpr
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀.ne' hp]
  exact hr

def primitivePath [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hf : StronglyMeasurable f)
    (hh : eLpNorm (majorant T f) p volume < ⊤) :
    C(Icc 0 T, Lp E p (volume : Measure X)) :=
  ⟨fun t => primitiveLp hf hh t.val,continuousOn_iff_continuous_restrict.mp
    (primitiveLp_continuous hp hf hh)⟩

theorem primitivePath_ae [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hf : StronglyMeasurable f)
    (hh : eLpNorm (majorant T f) p volume < ⊤) (t : Icc 0 T) :
    ⇑(primitivePath hp hf hh t) =ᵐ[volume] fun x => primitive T f (t.val,x) :=
  primitiveLp_ae hf hh t.val

theorem primitivePath_norm [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hf : StronglyMeasurable f)
    (hh : eLpNorm (majorant T f) p volume < ⊤) :
    ‖primitivePath hp hf hh‖ₑ ≤ eLpNorm (majorant T f) p volume := by
  rw [← ofReal_norm,← ENNReal.ofReal_toReal hh.ne]
  refine ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr ?_)
  intro t
  have h := ENNReal.toReal_mono hh.ne (primitiveLp_bound hf hh t.val)
  rw [toReal_enorm] at h
  exact h

end Curvature.Sharp
