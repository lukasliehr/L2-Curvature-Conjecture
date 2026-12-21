import Curvature.Weighted.Elliptic.Hardy.End

/-!
# Core and test estimates for the scalar Hardy inequality

In Lemma 16.9 the end tails start at twice the threshold. Their
complement is in the core covered by the unit balls. Estimate its
volume before applying Hölder so that the chart count only enters
the core term to the power one third.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Green (endCore endTail)
open Green.Capacity (gradientSize gradientSize_eq finite_union_two)
open Harmonic (volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound tests)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {S : ℝ}

def coreVolume := A.nc * A.Λ^(3/2:ℝ) * volume.real (Metric.ball (0:X) 1)

def hardyConstant (S : ℝ) :=
  1 + 2*A.ne*A.Λ^2 + A.coreVolume^(1/3:ℝ)*S

theorem coreVolume_nonneg : 0 ≤ A.coreVolume := by
  have hh := zero_lt_one.trans_le A.one
  unfold coreVolume
  positivity

theorem hardyConstant_one (hs : 0 ≤ S) : 1 ≤ A.hardyConstant S :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    (mul_nonneg (Real.rpow_nonneg A.coreVolume_nonneg _) hs)

variable [MeasurableSpace M] [BorelSpace M]

theorem volume_core :
    A.μ (endCore A.ends (2*A.R₀)) ≤ ENNReal.ofReal A.coreVolume := by
  have hΛ := zero_lt_one.trans_le A.one
  have h := (Green.endCore_mono A.ends
    (by linarith [A.radius] : 2*A.R₀ ≤ 4*A.R₀)).trans A.cover
  refine (measure_mono h).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (fun j => A.chart_ball_le (.inr j) 1)).trans_eq ?_))
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    coreVolume,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne,mul_assoc]

variable (h : SobolevBound hg S) (u : tests M)

include h in
theorem hardy_core : eLpNorm (A.divWeight u.val) 2
    (A.μ.restrict (endCore A.ends (2*A.R₀))) ≤
      ENNReal.ofReal (A.coreVolume^(1/3:ℝ)*S * gradientSize hg u) := by
  let K := endCore A.ends (2*A.R₀)
  letI : IsLocallyFiniteMeasure A.μ := (hg.toSmoothMetric.volumeMeasure_properties _).1
  have hv : MemLp u.val 6 A.μ :=
    u.property.1.continuous.memLp_of_hasCompactSupport u.property.2
  have hs := (Green.Energy.standing_iff.mp h).2 u
  rw [funext (Green.LapseEnergy.energy_length hg u.val)] at hs
  have h₆ : eLpNorm u.val 6 A.μ ≤ ENNReal.ofReal (S * gradientSize hg u) :=
    (ENNReal.ofReal_toReal hv.2.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hs)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (2:ℝ≥0∞) ≤ 6) (hv.restrict K).1
  rw [Measure.restrict_apply_univ,show 1/(2:ℝ≥0∞).toReal-1/(6:ℝ≥0∞).toReal=1/3
    by norm_num] at he
  refine (eLpNorm_mono (A.divWeight_le u.val)).trans (he.trans ?_)
  refine (mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h₆)
    (ENNReal.rpow_le_rpow A.volume_core (by norm_num : (0:ℝ) ≤ 1/3))).trans_eq ?_
  have hi := A.coreVolume_nonneg
  have hn := h.1
  rw [ENNReal.ofReal_rpow_of_nonneg hi (by norm_num),mul_comm,
    ← ENNReal.ofReal_mul (by positivity),mul_assoc]

include h in
theorem hardy_test :
    eLpNorm (A.divWeight u.val) 2 A.μ ≤ ENNReal.ofReal (A.hardyConstant S * gradientSize hg u) := by
  let V := fun i : Fin A.ne => endTail (A.ends i) (2*A.R₀)
  let U := fun b : Bool => if b then ⋃ i, V i else endCore A.ends (2*A.R₀)
  have he : ⋃ b, U b = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ i, V i
    · exact mem_iUnion.mpr ⟨true,hx⟩
    · exact mem_iUnion.mpr ⟨false,hx⟩
  have hs := finite_union_two A.μ U (A.divWeight u.val)
  rw [he,Measure.restrict_univ,Fintype.sum_bool] at hs
  have ht := (finite_union_two A.μ V (A.divWeight u.val)).trans
    (Finset.sum_le_sum (fun i _ => A.hardy_end u i))
  refine hs.trans ((add_le_add ht (A.hardy_core h u)).trans ?_)
  have hv : 0 ≤ gradientSize hg u := ENNReal.toReal_nonneg
  have hh := A.coreVolume_nonneg
  have hn := h.1
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold hardyConstant
  linarith only [hv]

end Curvature.Weighted.Elliptic.AtlasData
