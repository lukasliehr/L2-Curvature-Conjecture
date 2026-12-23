import Curvature.Restart.Completed.Spaces.Slice
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Jointly smooth leaf metrics

Setting of `st:restart:completed-wave:spaces`. The number `L` is the essential supremum in time of
the `L³(dx)` norms of the first spatial derivatives of the metric. Continuity in time and Fatou's
lemma give the bound on every leaf, including the two endpoints.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form christoffel)
open Sobolev

/-- Jointly smooth metrics on `[r,b] × ℝ³`, `r < b`, between `Λ⁻¹e` and `Λe`. -/
structure LeafMetrics (g : ℝ → Domain 3 → Form (Domain 3)) (r b Λ : ℝ) : Prop where
  lt : r < b
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Domain 3 => g z.1 z.2) (Icc r b ×ˢ univ)
  elliptic : ∀ t ∈ Icc r b, ∀ x, Elliptic (g t x) Λ

/-- `L = ‖D_xg‖_{L^∞(I;L³(dx))}` with Euclidean square sums. -/
def metricSlope (g : ℝ → Domain 3 → Form (Domain 3)) (r b : ℝ) : ℝ≥0∞ :=
  essSup (fun t => eLpNorm (fun x => arr₃ (fderiv ℝ (g t) x)) 3 volume) (volume.restrict (Icc r b))

section Joint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Domain 3 → V} {r b : ℝ}

/-- Slices of a jointly smooth map. -/
theorem slice_smooth (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Domain 3 => f z.1 z.2) (Icc r b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc r b) : ContDiff ℝ ∞ (f t) := by
  refine contDiffOn_univ.mp (hf.comp (f := fun x : Domain 3 => (t,x)) (by fun_prop) ?_)
  exact fun x _ => ⟨ht,mem_univ x⟩

/-- The spatial derivative of a jointly smooth map is jointly continuous. -/
theorem spatial_continuous (hrb : r < b)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Domain 3 => f z.1 z.2) (Icc r b ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Domain 3 => fderiv ℝ (f z.1) z.2) (Icc r b ×ˢ univ) := by
  set S : Set (ℝ × Domain 3) := Icc r b ×ˢ univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hrb).prod uniqueDiffOn_univ
  have hc := (hf.continuousOn_fderivWithin hS (by simp)).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Domain 3)))
  refine hc.congr fun z hz => ?_
  have hd := (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hi : HasFDerivWithinAt (fun x : Domain 3 => (z.1,x))
      (ContinuousLinearMap.inr ℝ ℝ (Domain 3)) univ z.2 :=
    (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt
  have hm : MapsTo (fun x : Domain 3 => (z.1,x)) univ S := fun x _ => ⟨hz.1,mem_univ x⟩
  have h := hd.comp z.2 hi hm
  exact (hasFDerivWithinAt_univ.mp h).fderiv

/-- A continuous map on the slab is continuous in time at every fixed point. -/
theorem time_tendsto {W : Type*} [TopologicalSpace W] {F : ℝ × Domain 3 → W}
    (hF : ContinuousOn F (Icc r b ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc r b) (x : Domain 3) :
    Tendsto (fun t => F (t,x)) (𝓝[Icc r b] s) (𝓝 (F (s,x))) := by
  refine (hF (s,x) ⟨hs,mem_univ x⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
  · exact ((continuous_id.prodMk continuous_const).tendsto s).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨ht,mem_univ x⟩

end Joint

theorem arr₃_continuous : Continuous (arr₃ : (Domain 3 →L[ℝ] Form (Domain 3)) → _) := by
  have h : IsLinearMap ℝ (arr₃ : (Domain 3 →L[ℝ] Form (Domain 3)) → _) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact h.mk'.continuous_of_finiteDimensional

namespace LeafMetrics

variable {g : ℝ → Domain 3 → Form (Domain 3)} {r b Λ : ℝ} (h : LeafMetrics g r b Λ)
include h

theorem derivative_continuous :
    ContinuousOn (fun z : ℝ × Domain 3 => fderiv ℝ (g z.1) z.2) (Icc r b ×ˢ univ) :=
  spatial_continuous h.lt h.smooth

/-- The essential bound in time holds on every leaf. -/
theorem slope_le {t : ℝ} (ht : t ∈ Icc r b) :
    eLpNorm (fun x => arr₃ (fderiv ℝ (g t) x)) 3 volume ≤ metricSlope g r b := by
  have ha : ∀ᵐ s : ℝ, s ∈ Icc r b →
      eLpNorm (fun x => arr₃ (fderiv ℝ (g s) x)) 3 volume ≤ metricSlope g r b :=
    (ae_restrict_iff' measurableSet_Icc).mp (ENNReal.ae_le_essSup _)
  have hd := (Measure.dense_of_ae ha).open_subset_closure_inter (isOpen_Ioo (a := r) (b := b))
  have hc := closure_minimal hd isClosed_closure
  rw [closure_Ioo h.lt.ne] at hc
  obtain ⟨s,hs,hts⟩ := mem_closure_iff_seq_limit.mp (hc ht)
  have hI (n) : s n ∈ Icc r b := Ioo_subset_Icc_self (hs n).1
  have hm (n) : AEStronglyMeasurable (fun x => arr₃ (fderiv ℝ (g (s n)) x))
      (volume : Measure (Domain 3)) :=
    (arr₃_continuous.comp ((slice_smooth h.smooth (hI n)).continuous_fderiv
      (by simp))).aestronglyMeasurable
  have hl (x : Domain 3) : Tendsto (fun n => arr₃ (fderiv ℝ (g (s n)) x)) atTop
      (𝓝 (arr₃ (fderiv ℝ (g t) x))) :=
    (arr₃_continuous.tendsto _).comp ((time_tendsto h.derivative_continuous ht x).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hts,.of_forall hI⟩))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ (.of_forall hl)).trans ?_
  exact (liminf_le_liminf (.of_forall fun n => (hs n).2 (hI n))).trans (liminf_const _).le

/-- Each leaf metric satisfies the hypotheses of the slice bounds with the real number `L`. -/
theorem slice (hL : metricSlope g r b < ⊤) {t : ℝ} (ht : t ∈ Icc r b) :
    SliceMetric (g t) Λ (metricSlope g r b).toReal where
  smooth := slice_smooth h.smooth ht
  elliptic := h.elliptic t ht
  nonneg := ENNReal.toReal_nonneg
  slope := by
    rw [ENNReal.ofReal_toReal hL.ne]
    exact h.slope_le ht

/-- The Christoffel coefficients are jointly continuous. -/
theorem christoffel_continuous :
    ContinuousOn (fun z : ℝ × Domain 3 => christoffel (g z.1) z.2) (Icc r b ×ˢ univ) := by
  have hi : ContinuousOn (fun z : ℝ × Domain 3 => (g z.1 z.2).inverse) (Icc r b ×ˢ univ) := by
    intro z hz
    have hv : (g z.1 z.2).IsInvertible :=
      (isPositiveOn_of isOpen_univ (slice_smooth h.smooth hz.1).contDiffOn
        (fun x _ => (h.elliptic _ hz.1 x).symm)
          fun x _ => (h.elliptic _ hz.1 x).positive.pos).invertible z.2 (mem_univ _)
    obtain ⟨e,he⟩ := hv
    have hc := (contDiffAt_map_inverse (n := 0) e).continuousAt
    rw [he] at hc
    exact hc.comp_continuousWithinAt (f := fun z : ℝ × Domain 3 => g z.1 z.2)
      (h.smooth.continuousOn z hz)
  have hk : Continuous (Chart.koszul (E := Domain 3)) := by
    have hl : IsLinearMap ℝ (Chart.koszul (E := Domain 3)) := by
      refine ⟨fun a c => ?_,fun t a => ?_⟩ <;>
      · ext u v w
        simp only [Chart.koszul_apply,add_apply,smul_apply,smul_eq_mul]
        ring
    exact hl.mk'.continuous_of_finiteDimensional
  have h₁ : ContinuousOn (fun z : ℝ × Domain 3 => Chart.koszul (fderiv ℝ (g z.1) z.2))
      (Icc r b ×ˢ univ) := hk.comp_continuousOn h.derivative_continuous
  have h₂ : ContinuousOn (fun z : ℝ × Domain 3 =>
      ContinuousLinearMap.compL ℝ (Domain 3) (Domain 3 →L[ℝ] ℝ) (Domain 3) (g z.1 z.2).inverse)
      (Icc r b ×ˢ univ) := (ContinuousLinearMap.continuous _).comp_continuousOn hi
  exact h₂.clm_comp h₁

end LeafMetrics

end Curvature.Restart.Completed
