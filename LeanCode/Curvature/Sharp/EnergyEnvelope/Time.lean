import Curvature.Sharp.Completeness
import Curvature.Sharp.Setting.Slices
import Curvature.Measure.Holder

/-!
# Quadratic increments of the energy blocks

Use the continuous L² sections and their actual Bochner increments.
Each fixed spatial multiplier commutes with the integral, so the same
quadratic rule holds at both time faces. No loss in the interval length
is involved.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Sharp.Energy
open Sobolev (L2Class Hs)
open Fourier.ProductL2 (slice mem_slice)
open Fourier.TimeSlices (length interval_eq interval_integrable)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {T t : ℝ}

theorem quadratic_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {f g : ℝ → V} (hf : MemLp f 2 (time T)) (hg : MemLp g 2 (time T))
    (hc : ContinuousOn f (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in (0:ℝ)..t, g s) (ht : t ∈ Icc 0 T) :
    ‖f t‖ₑ ^ 2 ≤ ‖f 0‖ₑ ^ 2 + 2 * eLpNorm g 2 (time T) * eLpNorm f 2 (time T) := by
  have hs : length 0 t ≤ time T := by
    rw [time_open]
    exact Measure.restrict_mono_set _ (Ioo_subset_Ioo_right ht.2)
  have he := Heat.time_product (innerSL ℝ) ht.1 ((hg.mono_measure hs).integrable (by norm_num))
    (hc.mono (Icc_subset_Icc_right ht.2)) (fun s h => hp s (Icc_subset_Icc_right ht.2 h))
  have hz : (fun r => ⟪f r,g r⟫) = (fun r => ⟪g r,f r⟫) :=
    funext fun _ => real_inner_comm ..
  change ⟪f t,f t⟫ - ⟪f 0,f 0⟫ =
    (∫ r in (0:ℝ)..t, ⟪g r,f r⟫) + ∫ r in (0:ℝ)..t, ⟪f r,g r⟫ at he
  simp only [real_inner_self_eq_norm_sq,hz,interval_eq ht.1] at he
  let I := ∫ r, ⟪g r,f r⟫ ∂length 0 t
  have hi : ‖I‖ₑ ≤ eLpNorm g 2 (time T) * eLpNorm f 2 (time T) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono' hs le_rfl).trans ?_)
    rw [← eLpNorm_one_eq_lintegral_enorm]
    refine (eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) hg.1 hf.1 zero_le_one ?_).trans_eq
      (by rw [ENNReal.ofReal_one,one_mul])
    filter_upwards with r
    rw [Real.norm_eq_abs,one_mul]
    exact abs_real_inner_le_norm ..
  have ha : ‖f t‖^2 ≤ ‖f 0‖^2 + 2 * |I| := by
    change ‖f t‖^2 - ‖f 0‖^2 = I + I at he
    linarith [le_abs_self I]
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal ha).trans ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat,← Real.enorm_eq_ofReal_abs,mul_assoc]
  exact add_le_add_right (mul_le_mul_right hi _) _

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (u : Energy T F) (C : Cutoff)
attribute [local instance] complete sepE sep

def bandValue (j : ℕ) (s : ℝ) := project C j (u.value s)
def bandDt (j : ℕ) (s : ℝ) := project C j (slice volume u.dt s)

def dSize (j : ℕ) := eLpNorm (u.bandDt C j) 2 (time T)
def spatialSize (j : ℕ) := ENNReal.ofReal (scale j) * eLpNorm (u.bandValue C j) 2 (time T)
def traceSize (j : ℕ) :=
  ENNReal.ofReal (scale j ^ (1/2:ℝ)) * eLpNorm (u.bandValue C j) ⊤ (time T)
def N (j : ℕ) := u.dSize C j + u.spatialSize C j + u.traceSize C j

theorem dSize_le (j : ℕ) : u.dSize C j ≤ u.N C j := le_self_add.trans le_self_add
theorem spatialSize_le (j : ℕ) : u.spatialSize C j ≤ u.N C j := le_add_self.trans le_self_add
theorem traceSize_le (j : ℕ) : u.traceSize C j ≤ u.N C j := le_add_self

theorem value_mem : MemLp u.value 2 (time T) :=
  (mem_slice u.v_measurable u.v_mem).1.ae_eq u.value_ae.symm

theorem dt_slice_mem : MemLp (slice volume u.dt) 2 (time T) :=
  (mem_slice u.dt_measurable u.dt_mem).1

theorem bandValue_mem (j : ℕ) : MemLp (u.bandValue C j) 2 (time T) :=
  (project (E := F) C j).comp_memLp' u.value_mem

theorem bandDt_mem (j : ℕ) : MemLp (u.bandDt C j) 2 (time T) :=
  (project (E := F) C j).comp_memLp' u.dt_slice_mem

theorem bandValue_continuous (j : ℕ) : ContinuousOn (u.bandValue C j) (Icc 0 T) :=
  (project C j).continuous.comp_continuousOn u.value_continuous

theorem bandValue_eq (j : ℕ) (ht : t ∈ Icc 0 T) :
    u.bandValue C j t = u.bandValue C j 0 + ∫ s in (0:ℝ)..t, u.bandDt C j s := by
  have hm := u.dt_slice_mem.integrable (by norm_num)
  rw [time_open] at hm
  have hi := interval_integrable hm (left_mem_Icc.mpr u.pos.le) ht
  have he := congrArg (project C j) (u.value_increment 0 (left_mem_Icc.mpr u.pos.le) t ht)
  rw [map_sub,← (project C j).intervalIntegral_comp_comm hi] at he
  exact sub_eq_iff_eq_add'.mp he

theorem trace_point (j : ℕ) (ht : t ∈ Icc 0 T) :
    ENNReal.ofReal (scale j ^ (1/2:ℝ)) * ‖u.bandValue C j t‖ₑ ≤ u.traceSize C j := by
  rw [traceSize,time_sup u.pos (u.bandValue_continuous C j)]
  apply mul_le_mul_right
  exact le_iSup₂_of_le t ht le_rfl

theorem trace_le (j : ℕ) (ht : t ∈ Icc 0 T) :
    ENNReal.ofReal (scale j ^ (1/2:ℝ)) * ‖u.bandValue C j t‖ₑ ≤ u.N C j :=
  (u.trace_point C j ht).trans (u.traceSize_le C j)

theorem traceSize_sq (j : ℕ) :
    u.traceSize C j ^ 2 = ENNReal.ofReal (scale j) *
      (eLpNorm (u.bandValue C j) ⊤ (time T)) ^ 2 := by
  rw [traceSize,mul_pow,← Real.sqrt_eq_rpow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (scale_pos j).le]

attribute [local instance 50] InnerProductSpace.complexToReal

theorem trace_bound (j : ℕ) :
    u.traceSize C j ^ 2 ≤ ENNReal.ofReal (scale j) * ‖u.bandValue C j 0‖ₑ ^ 2 +
      2 * u.dSize C j * u.spatialSize C j := by
  have he : eLpNorm (u.bandValue C j) ⊤ (time T) ^ 2 ≤ ‖u.bandValue C j 0‖ₑ ^ 2 +
      2 * u.dSize C j * eLpNorm (u.bandValue C j) 2 (time T) := by
    rw [time_sup u.pos (u.bandValue_continuous C j)]
    simp only [ENNReal.iSup_pow_of_ne_zero (show (2:ℕ) ≠ 0 by decide)]
    exact iSup₂_le fun t ht => quadratic_bound (u.bandValue_mem C j) (u.bandDt_mem C j)
      (u.bandValue_continuous C j) (fun _ => u.bandValue_eq C j) ht
  rw [traceSize_sq]
  refine (mul_le_mul_right he _).trans_eq ?_
  rw [spatialSize,mul_add]
  ac_rfl

end Curvature.Sharp.Energy
