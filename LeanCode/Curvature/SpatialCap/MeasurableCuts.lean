import Curvature.SpatialCap.MeasurableCuts.Norms

/-!
# Measurable norms on the actual cuts

Part 19, Lemma 129.1 (`st:fm193-1:measurable-cuts`). For the
cylinder use the closed time interval. The cut norms are Borel
on the entire real line and vanish outside the comparison window.
For each fixed face the section area is the induced area, including
the intersection with the boundary sphere.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {f : ChartPoint → E} {q : ℝ≥0∞}

theorem Region.measurable_cuts (R : Region C) (hf : Measurable (p.K.restrict f)) (hq : 1 ≤ q) :
    Measurable (fun s : times => eLpNorm (fun x => f (s.val,x)) q
      ((C.μ s.val).restrict (ball 0 p.R₂))) ∧
    Measurable (fun s : times => Lorentz.weak ((C.μ s.val).restrict (ball 0 p.R₂))
      (fun x => f (s.val,x)) 3) ∧
    Measurable (fun s => eLpNorm (fun x => f (s,x)) q ((C.μ s).restrict (R.cut s))) ∧
    Measurable (fun s => Lorentz.weak ((C.μ s).restrict (R.cut s)) (fun x => f (s,x)) 3) := by
  obtain ⟨hl,hw⟩ := C.borel.norms p.measurable p.subset hf hq
  have he (s : times) : {x | (s.val,x) ∈ p.K} = ball (0:X) p.R₂ := by
    ext x
    exact ⟨fun h => h.2,fun hx => ⟨s.property,hx⟩⟩
  have ho : R.Ω ⊆ p.K := fun _ hz => hz.1.1
  have hm : Measurable (R.Ω.restrict f) :=
    hf.comp (measurable_inclusion ho)
  refine ⟨?_,?_,C.borel.norms R.compact.measurableSet (ho.trans p.subset) hm hq⟩
  · simpa only [Function.comp_def,he] using hl.comp (measurable_subtype_coe (p := fun s => s ∈ times))
  · simpa only [Function.comp_def,he] using hw.comp (measurable_subtype_coe (p := fun s => s ∈ times))

theorem Face.measurable_cut (H : Face C) (R : Region C)
    (hf : Measurable (H.inside.restrict f)) (hq : 1 ≤ q) :
    Measurable (fun s => eLpNorm (fun x => f (s,x)) q ((H.area s).restrict (H.cutSection R s))) := by
  let U := H.inside ∩ R.Ω
  have hm : Measurable (U.restrict f) :=
    hf.comp (measurable_inclusion (show U ⊆ H.inside from inter_subset_left))
  have he (s : ℝ) : H.cutSection R s = {x | (s,x) ∈ U} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,h.2.1.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  simp_rw [he]
  exact (H.borel.norms (H.measurable.inter R.compact.measurableSet)
    (fun _ hz => hz.1.1.1) hm hq).1

namespace Region

variable (R : Region C)

theorem cut_empty {s : ℝ} (hs : s ∉ p.window) : R.cut s = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => hs (R.cut_iff.mp hx).1

omit [MeasurableSpace E] [BorelSpace E] in
theorem zero_off_window (f : ChartPoint → E) (q : ℝ≥0∞) {s : ℝ} (hs : s ∉ p.window) :
    eLpNorm (fun x => f (s,x)) q ((C.μ s).restrict (R.cut s)) = 0 ∧
    Lorentz.weak ((C.μ s).restrict (R.cut s)) (fun x => f (s,x)) 3 = 0 ∧
    ∀ H : Face C,
      eLpNorm (fun x => f (s,x)) q ((H.area s).restrict (H.cutSection R s)) = 0 := by
  simp [Face.cutSection,R.cut_empty hs,Lorentz.weak_eq_rat _ _ (by norm_num : (0:ℝ) < 3),
    Lorentz.distribution]

theorem volume_bound : C.dV R.Ω ≤ ENNReal.ofReal (p.Λ^(3/2:ℝ)) * volume (ball (0:X) p.R₂) := by
  have hs : R.Ω ⊆ p.K := fun _ hz => hz.1.1
  rw [Cylinder.dV,withDensity_apply _ R.compact.measurableSet,
    Measure.restrict_restrict_of_subset hs]
  refine (lintegral_mono_set hs).trans ?_
  have he : volume p.K = volume (ball (0:X) p.R₂) := by
    rw [Parameters.K,Measure.volume_eq_prod,Measure.prod_prod,times,Real.volume_Icc]
    norm_num
  rw [← he,← setLIntegral_const]
  refine setLIntegral_mono' p.measurable (fun z hz => ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (C.lapse _ hz).2).trans
    (C.density_bounds (p.subset hz)).2

theorem volume_finite : C.dV R.Ω < ⊤ :=
  R.volume_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

end Region
end Curvature.SpatialCap
