import Curvature.SpatialCap.Cut.Fill
import Curvature.Analysis.Lorentz.Rearrangement
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Restriction of spatial and optical terms

Only the volume norms discard a set of zero slice measure. In the
section inequality the entire closed ball is retained.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

namespace Cylinder
variable (C : Cylinder p) {s : ℝ} {U : Set X}

theorem measure_bound (hs : s ∈ times) (hU : U ⊆ ball (0:X) p.R₂) :
    C.μ s U ≤ ENNReal.ofReal (p.Λ^(3/2:ℝ)) * volume (ball (0:X) p.R₂) := by
  refine (measure_mono hU).trans ?_
  rw [μ,withDensity_apply _ measurableSet_ball,← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_ball fun x _ =>
    ENNReal.ofReal_le_ofReal (C.density_bounds (z := (s,x)) ⟨hs,trivial⟩).2

theorem lower_norm {E : Type*} [NormedAddCommGroup E] {f : X → E} {a b : ℝ≥0∞}
    (hs : s ∈ times) (hU : U ⊆ ball (0:X) p.R₂)
    (hf : AEStronglyMeasurable f ((C.μ s).restrict U)) (ha : 0 < a) (hab : a ≤ b) :
    eLpNorm f a ((C.μ s).restrict U) ≤ eLpNorm f b ((C.μ s).restrict U) *
      (ENNReal.ofReal (p.Λ^(3/2:ℝ)) * volume (ball (0:X) p.R₂)) ^ (1 / a.toReal - 1 / b.toReal) := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hab hf).trans (mul_le_mul_right ?_ _)
  rw [Measure.restrict_apply_univ]
  apply ENNReal.rpow_le_rpow (C.measure_bound hs hU)
  rw [one_div,one_div,← ENNReal.toReal_inv,← ENNReal.toReal_inv]
  exact sub_nonneg.mpr (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr ha.ne')
    (ENNReal.inv_le_inv.mpr hab))

end Cylinder

theorem Face.cut_measurable (H : Face C) (R : Region C) (s : ℝ) :
    MeasurableSet (H.cutSection R s) := by
  have he : H.cutSection R s = (fun x => (s,x)) ⁻¹' (H.inside ∩ R.Ω) := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,h.2.1.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he]
  exact (H.measurable.inter R.compact.measurableSet).preimage
    (measurable_const.prodMk measurable_id)

namespace Region
variable (R : Region C) {E : Type*} [NormedAddCommGroup E]

theorem cut_measure_le (s : ℝ) :
    (C.μ s).restrict (R.cut s) ≤ (C.μ s).restrict (ball (0:X) (p.R s)) := by
  apply Measure.restrict_mono_ae
  have hn : C.μ s (sphere (0:X) (p.R s)) = 0 :=
    (withDensity_absolutelyContinuous _ _) (Measure.addHaar_sphere _ _ _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with x hx
  intro hc
  exact lt_of_le_of_ne (mem_closedBall.mp (R.cut_iff.mp hc).2.1) (fun h => hx (mem_sphere.mpr h))

omit [NormedAddCommGroup E] in
theorem fill_ae (s : ℝ) (n : ℕ) (z : ChartPoint → E) :
    (fun x => z (s,x)) =ᵐ[(C.μ s).restrict (R.cut s)] R.fill s n z := by
  filter_upwards [ae_restrict_mem (R.cut_measurable s)] with x hx
  exact congrArg z (R.fill_fixed s n hx).eq_of_nhds.symm

theorem fill_volume (s : ℝ) (n : ℕ) (z : ChartPoint → E) :
    eLpNorm (fun x => z (s,x)) 6 ((C.μ s).restrict (R.cut s)) +
      Lorentz.two ((C.μ s).restrict (R.cut s)) (fun x => z (s,x)) 6 ≤
    eLpNorm (R.fill s n z) 6 ((C.μ s).restrict (ball 0 (p.R s))) +
      Lorentz.two ((C.μ s).restrict (ball 0 (p.R s))) (R.fill s n z) 6 := by
  have he := R.fill_ae s n z
  rw [eLpNorm_congr_ae he,Lorentz.two_congr (he.mono fun _ hx => congrArg nnnorm hx)]
  refine add_le_add (eLpNorm_mono_measure _ (R.cut_measure_le s)) ?_
  have hd : Lorentz.distribution ((C.μ s).restrict (R.cut s)) (R.fill s n z) ≤
      Lorentz.distribution ((C.μ s).restrict (ball 0 (p.R s))) (R.fill s n z) :=
    fun _ => R.cut_measure_le s _
  have hr := Lorentz.rearrangement_mono_of_distribution hd
  rw [Lorentz.six_two,Lorentz.six_two]
  exact ENNReal.rpow_le_rpow
    (lintegral_mono fun t => mul_le_mul_right (pow_le_pow_left₀ zero_le (hr t) 2) _) (by norm_num)

theorem fill_section (s : ℝ) (n : ℕ) (z : ChartPoint → E) (H : Face C) :
    eLpNorm (fun x => z (s,x)) 4 ((H.area s).restrict (H.cutSection R s)) ≤
      eLpNorm (R.fill s n z) 4 ((H.area s).restrict (H.closedSection s)) := by
  have he : (fun x => z (s,x)) =ᵐ[(H.area s).restrict (H.cutSection R s)] R.fill s n z := by
    filter_upwards [ae_restrict_mem (H.cut_measurable R s)] with x hx
    exact congrArg z (R.fill_fixed s n hx.2).eq_of_nhds.symm
  rw [eLpNorm_congr_ae he]
  have hh : H.cutSection R s ⊆ H.closedSection s :=
    fun _ hx => ⟨hx.1,(R.cut_iff.mp hx.2).2.1⟩
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hh le_rfl)

end Region
end Curvature.SpatialCap
