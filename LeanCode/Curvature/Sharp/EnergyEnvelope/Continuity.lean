import Curvature.Sharp.EnergyEnvelope.Bounds

/-!
# Continuity of the actual half-order sections

The blockwise increments approach zero individually. Four times the
summable square trace sequence dominates their weighted squares at
all times, so dominated convergence on the counting measure applies
directly to the lower square-sum comparison.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.Energy
open Sobolev (L2Class Hs)

variable {T t s : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (u : Energy T F) (C : Cutoff)
attribute [local instance] complete sepE sep

def halfBlock (v : L2Class 2 F) (j : ℕ) :=
  ENNReal.ofReal (scale j) * ‖project C j v‖ₑ ^ 2

theorem half_lower (v : L2Class 2 F) :
    hSize (1/2) (𝓕 v : L2Class 2 F) ^ 2 ≤ 28 * ∑' j, halfBlock C v j := by
  have h := (project_square_sum C (1/2) v).1
  norm_num [show (-2:ℝ) * |(1/2:ℝ)| = -1 by norm_num] at h
  refine le_trans ?_ (mul_le_mul_right h (28:ℝ≥0∞))
  rw [← mul_assoc]
  have he : (28:ℝ≥0∞) * ENNReal.ofReal (1/28) = 1 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [he,one_mul]

theorem halfBlock_le (j : ℕ) (ht : t ∈ Icc 0 T) :
    halfBlock C (u.value t) j ≤ u.traceSize C j ^ 2 := by
  rw [halfBlock,traceSize_sq,time_sup u.pos (u.bandValue_continuous C j)]
  apply mul_le_mul_right
  apply pow_le_pow_left'
  exact le_iSup₂_of_le t ht le_rfl

theorem halfBlock_sub (j : ℕ) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    halfBlock C (u.value s - u.value t) j ≤ 4 * u.traceSize C j ^ 2 := by
  let A := eLpNorm (u.bandValue C j) ⊤ (time T)
  have he {r : ℝ} (hr : r ∈ Icc 0 T) : ‖project C j (u.value r)‖ₑ ≤ A := by
    rw [show A = _ from time_sup u.pos (u.bandValue_continuous C j)]
    exact le_iSup₂_of_le r hr le_rfl
  have hh : ‖project C j (u.value s - u.value t)‖ₑ ≤ 2 * A := by
    rw [map_sub,two_mul]
    exact enorm_sub_le.trans (add_le_add (he hs) (he ht))
  rw [halfBlock,traceSize_sq]
  refine (mul_le_mul_right (pow_le_pow_left' hh 2) _).trans_eq ?_
  unfold A
  ring

theorem halfBlock_tendsto (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => ∑' j, halfBlock C (u.value s - u.value t) j)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  let d (s : ℝ) (j : ℕ) := halfBlock C (u.value s - u.value t) j
  have hdom : (∫⁻ j : ℕ, 4 * u.traceSize C j ^ 2 ∂Measure.count) ≠ ⊤ := by
    rw [lintegral_count,ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) (u.trace_sum_finite C).ne
  have hl (j : ℕ) : Tendsto (fun s => d s j) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hu : Tendsto (fun s => u.value s - u.value t) (𝓝[Icc 0 T] t) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr (u.value_continuous t ht)
    have hv := ((project (E := F) C j).continuous.tendsto 0).comp hu
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (scale j))
      ((ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp hv.enorm)
      (.inr ENNReal.ofReal_ne_top)
    simpa only [Function.comp_def,d,halfBlock,map_zero,enorm_zero,ENNReal.rpow_two,
      zero_pow (by decide : 2 ≠ 0),mul_zero] using h
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count)
    (l := 𝓝[Icc 0 T] t) (F := d) (f := fun _ => 0) _
    (.of_forall fun s => measurable_of_countable (d s))
    ((show ∀ᶠ s in 𝓝[Icc 0 T] t, s ∈ Icc 0 T from self_mem_nhdsWithin).mono
      fun _ hs => .of_forall fun j => u.halfBlock_sub C j ht hs)
    hdom (.of_forall hl)
  simpa only [lintegral_zero,lintegral_count,tsum_zero] using h

include C in
theorem half_sq (ht : t ∈ Icc 0 T) :
    hSize (1/2) (𝓕 (u.value t) : L2Class 2 F) ^ 2 ≤ (35 * ENNReal.ofReal u.E) ^ 2 := by
  refine (half_lower C _).trans ((mul_le_mul_right
    ((ENNReal.tsum_le_tsum (fun j => u.halfBlock_le C j ht)).trans (u.trace_energy C)) _).trans ?_)
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul_left (by norm_num : (28:ℝ≥0∞) * 42 ≤ 35^2) _

include C in
theorem half_member (ht : t ∈ Icc 0 T) :
    ∃ z : H (1/2) F, Hs.physical (by norm_num) z = u.value t ∧ ‖z‖ ≤ 35 * u.E := by
  have h : hSize (1/2) (𝓕 (u.value t) : L2Class 2 F) ≤ 35 * ENNReal.ofReal u.E := by
    apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
    rw [ENNReal.rpow_two,ENNReal.rpow_two]
    exact u.half_sq C ht
  obtain ⟨z,hz,_⟩ := (finite_iff (Lp.aestronglyMeasurable
    (𝓕 (u.value t) : L2Class 2 F))).mp (h.trans_lt (by finiteness))
  refine ⟨z,(Lp.fourierTransformₗᵢ X F).injective (Lp.ext
    ((Hs.fourier_physical _ z).trans hz)),?_⟩
  rw [← hSize_congr (1/2) hz,hSize_frequency] at h
  have hn := ENNReal.toReal_mono (by finiteness) h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal u.E_nonneg,toReal_enorm,
    ENNReal.toReal_ofNat] using hn

include C in
theorem continuous_half_of_physical {z : ℝ → H (1/2) F}
    (hz : ∀ t ∈ Icc 0 T, Hs.physical (by norm_num) (z t) = u.value t) :
    ContinuousOn z (Icc 0 T) := by
  intro t ht
  have hh := ENNReal.Tendsto.const_mul (a := 28) (u.halfBlock_tendsto C ht)
    (.inr (by norm_num))
  rw [mul_zero] at hh
  have hs : Tendsto (fun s => ‖z s - z t‖ₑ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hst
    have he := half_lower C (u.value s - u.value t)
    rw [← hz s hst,← hz t ht,← map_sub] at he ⊢
    rw [hSize_congr _ (Hs.fourier_physical _ _),hSize_frequency] at he
    exact he
  rw [ContinuousWithinAt,tendsto_iff_enorm_sub_tendsto_zero]
  have h := (ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,← ENNReal.rpow_two,ENNReal.rpow_rpow_inv two_ne_zero,
    ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 2⁻¹)] using h

end Curvature.Sharp.Energy
