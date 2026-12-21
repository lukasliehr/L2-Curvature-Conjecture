import Curvature.Geometry.ParameterRegularity.Joint
import Curvature.Analysis.CompactParameter
import Curvature.Hilbert.Limits
import Curvature.Geometry.AlongMap.Mixed

/-!
# Commuting the time derivative with a spatial word

For `st:fd010-1:parameter-calculus`, differentiate a spatial increment
integral with respect to time within the interval. This works at the
included endpoints because the compact integral lemma uses only times
in the interval. The fundamental theorem recovers a genuine spatial
line derivative of the time derivative.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parameter
open Sobolev (Domain axis)

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : Set ℝ} {U : Set (Domain d)} {f : ℝ × Domain d → E} {t : ℝ} {x : Domain d}

private theorem time_increment (h : Regular I U f) (i : Fin d) (ht : t ∈ I)
    {a b : ℝ} (hab : a ≤ b) (hs : ∀ u ∈ Icc a b, x + u • axis i ∈ U) :
    time I f (t,x + b • axis i) - time I f (t,x + a • axis i) =
      ∫ u in a..b, time I (Parameter.space i f) (t,x + u • axis i) := by
  let γ := fun u : ℝ => x + u • axis i
  have hc : Continuous γ := by unfold γ; fun_prop
  let H := fun s u => space i f (s,γ u)
  let P := fun s u => time I (Parameter.space i f) (s,γ u)
  have he (s) (hs' : s ∈ I) : (∫ u in Icc a b, H s u) = f (s,γ b) - f (s,γ a) := by
    have hc₁ := (continuous_slice h.base.continuous hs').comp hc.continuousOn hs
    have hc₂ := (continuous_slice (h.space i).base.continuous hs').comp hc.continuousOn hs
    have hd (u) (hu : u ∈ Ioo a b) :
        HasDerivAt (fun v => f (s,γ v)) (H s u) u :=
      AlongMap.line_at (h.base.hasSpace i s hs' _ (hs u (Ioo_subset_Icc_self hu))).lineDifferentiableAt
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
    exact (Hilbert.segment_increments (f := fun u => f (s,γ u)) (h := H s) hab hc₁ hc₂ hd).1.symm
  have hm : MapsTo (fun z : ℝ × ℝ => (z.1,γ z.2)) (I ×ˢ Icc a b) (I ×ˢ U) :=
    fun z hz => ⟨hz.1,hs _ hz.2⟩
  have hs₀ := h.space i
  have ht' := hasDerivWithinAt_setIntegral_compact (μ := volume) (f := H) (g := P)
    h.interval.convex isCompact_Icc
    (hs₀.base.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn hm)
    (hs₀.base.continuousTime.comp (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn hm)
    (fun s hs' u hu => hs₀.base.hasTime s hs' _ (hs _ hu)) ht
  have hd := (h.base.hasTime t ht _ (hs b (right_mem_Icc.mpr hab))).sub
    (h.base.hasTime t ht _ (hs a (left_mem_Icc.mpr hab)))
  have he' := (hd.congr (f₁ := fun s => ∫ u in Icc a b, H s u) he (he _ ht)).derivWithin
    (h.uniqueDiff t ht)
  rw [← he',ht'.derivWithin (h.uniqueDiff t ht),integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

theorem Regular.space_time (h : Regular I U f) (i : Fin d) (ht : t ∈ I) (hx : x ∈ U) :
    HasLineDerivAt ℝ (fun y => time I f (t,y)) (time I (Parameter.space i f) (t,x)) x (axis i) := by
  let γ := fun u : ℝ => x + u • axis i
  let P := fun u => time I (Parameter.space i f) (t,γ u)
  have hc : Continuous γ := by unfold γ; fun_prop
  have ho : IsOpen (γ ⁻¹' U) := h.openSpace.preimage hc
  have h₀ : (0:ℝ) ∈ γ ⁻¹' U := by simpa [γ] using hx
  have hp : ContinuousOn P (γ ⁻¹' U) :=
    (continuous_slice (h.space i).base.continuousTime ht).comp hc.continuousOn fun _ hu => hu
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0)
    (IntervalIntegrable.refl (μ := volume)) (hp.stronglyMeasurableAtFilter ho _ h₀)
    (hp.continuousAt (ho.mem_nhds h₀))
  have he : P 0 = time I (Parameter.space i f) (t,x) := by simp [P,γ]
  rw [he] at hd
  refine (hd.add_const (time I f (t,x))).congr_of_eventuallyEq ?_
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho _ h₀
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with u hu
  have hseg := ((convex_ball (0:ℝ) r).ordConnected.uIcc_subset (mem_ball_self hr) hu).trans hr'
  have H : time I f (t,γ u) - time I f (t,x) = ∫ s in (0:ℝ)..u, P s := by
    rcases le_total (0:ℝ) u with hu' | hu'
    · rw [uIcc_of_le hu'] at hseg
      simpa only [P,γ,zero_smul,add_zero] using time_increment (x := x) h i ht hu' hseg
    · rw [uIcc_of_ge hu'] at hseg
      rw [intervalIntegral.integral_symm,← neg_sub]
      have hrev := time_increment (x := x) h i ht hu' hseg
      simpa only [P,γ,zero_smul,add_zero] using congrArg Neg.neg hrev
  exact sub_eq_iff_eq_add.mp H

theorem Regular.commute (h : Regular I U f) (l : List (Fin d)) :
    EqOn (spatial l (time I f)) (time I (spatial l f)) (I ×ˢ U) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    exact fun z hz => (space_congr h.openSpace ih i hz).trans
      ((h.word l).space_time i hz.1 hz.2).lineDeriv

theorem Regular.time_smooth (h : Regular I U f) (ht : t ∈ I) :
    ContDiffOn ℝ ∞ (fun x => time I f (t,x)) U := by
  refine smooth_slice (f := time I f) (t := t) h.openSpace (fun l => ?_) (fun l i x hx => ?_)
  · exact (continuous_slice (h.level l).continuousTime ht).congr
      (fun x hx => h.commute l (show (t,x) ∈ I ×ˢ U from ⟨ht,hx⟩))
  · rw [h.commute (i :: l) (show (t,x) ∈ I ×ˢ U from ⟨ht,hx⟩)]
    exact ((h.word l).space_time i ht hx).congr_of_eventuallyEq
      ((h.openSpace.eventually_mem hx).mono fun y hy => h.commute l ⟨ht,hy⟩)

end Curvature.Parameter
