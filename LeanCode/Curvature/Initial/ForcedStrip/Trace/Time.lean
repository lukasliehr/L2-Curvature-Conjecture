import Curvature.Initial.PlanarHeat.Path

/-!
# Quadratic estimates for a closed time interval

For `st:fe062-2:graph-trace`, integrate the square of a primitive
against the exact length of its variable interval. On [-2,2]
the resulting factor is eight.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.ForcedStrip.Trace

open Parabolic
open PlanarHeat (I measure l2 mem)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 420000

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {v : ℝ → E}

theorem square (h : MemLp v 2 (measure 2)) :
    l2 2 v ^ 2 = ∫ s, ‖v s‖ ^ 2 ∂measure 2 := by
  rw [l2,h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (x := ∫ s, ‖v s‖ ^ 2 ∂measure 2) (n := 2) (by positivity) (by decide)

theorem cauchy {w : ℝ → F} (hv : MemLp v 2 (measure 2)) (hw : MemLp w 2 (measure 2)) :
    (∫ s, ‖v s‖ * ‖w s‖ ∂measure 2) ≤ l2 2 v * l2 2 w := by
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := PlanarHeat.measure 2)
    (f := fun t => ‖v t‖) (g := fun t => ‖w t‖) Real.HolderConjugate.two_two
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
    (by simpa using hv.norm) (by simpa using hw.norm)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,← square hv,← square hw,
    Real.sqrt_sq (show 0 ≤ l2 2 v from ENNReal.toReal_nonneg),
    Real.sqrt_sq (show 0 ≤ l2 2 w from ENNReal.toReal_nonneg)] using he

theorem weighted_time : (∫ t, (t+2) ∂measure 2) = 8 := by
  rw [PlanarHeat.measure,I,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),
    intervalIntegral.integral_add ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _) ((show Continuous (fun _ : ℝ => (2:ℝ)) from continuous_const).intervalIntegrable _ _),integral_id,
    intervalIntegral.integral_const]
  norm_num

theorem increment {t : ℝ} (ht : t ∈ I 2) {u : ℝ → ℝ} {a : ℝ → E} {b : ℝ → F}
    {d : ℝ → ℝ} (hu : ContinuousOn u (I 2)) (hd : ContinuousOn d (I 2))
    (hder : ∀ s ∈ I 2, HasDerivWithinAt u (d s) (I 2) s)
    (hz : u (-2) = 0) (ha : ContinuousOn a (I 2)) (hb : ContinuousOn b (I 2))
    (h : ∀ s ∈ I 2, d s ≤ 2 * (‖a s‖ * ‖b s‖)) :
    u t ≤ 2 * l2 2 a * l2 2 b := by
  have hm : Icc (-2) t ⊆ I 2 := Icc_subset_Icc_right ht.2
  have he := integral_continuous_derivative ht.1 hm hu hd hder
  rw [hz,sub_zero,intervalIntegral.integral_of_le ht.1,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at he
  rw [← he,mul_assoc]
  have hi := (mem ha).norm.integrable_mul (mem hb).norm
  have hμ : (volume : Measure ℝ).restrict (Icc (-2) t) ≤ measure 2 :=
    Measure.restrict_mono_set _ hm
  refine le_trans (integral_mono_ae
    ((hd.mono hm).integrableOn_compact isCompact_Icc) ((hi.mono_measure hμ).const_mul 2)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => h s (hm hs))) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((integral_mono_measure hμ
    (.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi).trans
    (cauchy (mem ha) (mem hb))) (by norm_num)

variable [InnerProductSpace ℝ E] [CompleteSpace E] {u : ℝ → E}

theorem primitive (hu : ContinuousOn u (I 2)) (hv : ContinuousOn v (I 2))
    (hd : ∀ s ∈ I 2, HasDerivWithinAt u (v s) (I 2) s) (hz : u (-2) = 0) :
    l2 2 u ≤ 2 * √2 * l2 2 v := by
  let L := ContinuousLinearMap.id ℝ E
  obtain ⟨w,hw,_,hw'⟩ := PlanarHeat.triple (i := L) (j := L)
    (by norm_num : (0:ℝ) < 2+2) hu hv hz hd
  have ht (s : ℝ) (hs : s ∈ I 2) : ‖u s‖^2 ≤ (s+2) * l2 2 v ^ 2 := by
    let t : Energy.Times (2+2) := ⟨s+2,by constructor <;> linarith [hs.1,hs.2]⟩
    have hc := (HeatInverse.zero_trace w).1 t
    rw [hw t,hw'] at hc
    have hb : ‖u s‖ ≤ √(s+2) * l2 2 v := by
      have hh := HeatInverse.prefix_le (PlanarHeat.translated hv) t
      rw [PlanarHeat.translated_norm _ hv (PlanarHeat.translated_ae hv)] at hh
      have he : PlanarHeat.shift t = s := add_sub_cancel_right _ _
      rw [he] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by
      rw [mul_pow,Real.sq_sqrt (by linarith [hs.1] : 0 ≤ s+2)])
  have h₁ : Integrable (fun s => s+2) (measure 2) :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have h₂ := (memLp_two_iff_integrable_sq_norm (mem hu).1).mp (mem hu)
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  rw [square (mem hu)]
  refine (integral_mono_ae h₂ (h₁.mul_const (l2 2 v ^ 2)) ?_).trans_eq ?_
  · exact (ae_restrict_mem measurableSet_Icc).mono ht
  · rw [integral_mul_const,weighted_time,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    unfold l2
    ring

end Curvature.Initial.ForcedStrip.Trace
