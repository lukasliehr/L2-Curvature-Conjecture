import Curvature.Optical.Buffer.SliceTrace
import Curvature.Optical.Lapse.Bounds.Norms
import Curvature.Optical.MassiveShear.Estimates.Realize

/-!
# From the own faces to the volume

For Theorem `st:a19-shear-sector:comparison`. By the coarea formula `dV = ds (n b dt dA)` at a
fixed angle, with `n ≤ 1`, `b ≤ A` and `|u| ≤ B` on the support of `G`, the norm of `G` in
`L^q(dV)` is at most `(2BA)^{1/q}` times the supremum of its norms on the faces. The volume of a
ball is finite, and the fourth norm is bounded by the second and the sixth.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.MassiveShear.Comparison

open Angular (Space Sphere)
open Buffer (BufferSlab)
open PhaseSlab (face slabVolume)

variable {S Λ A B : ℝ} (Q : BufferSlab S Λ) {θ : Sphere} {F : ℝ × Space → ℝ} {q N : ℝ≥0∞}

/-- The volume of a function in terms of its norms on the faces at one angle. -/
theorem volume_le (hA : ∀ t ∈ Icc 0 S, ∀ x, Q.b (t,x) θ ≤ A) (hF : Measurable F)
    (hu : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → F p ≠ 0 → |Q.phase.u (p.1,p.2,θ)| ≤ B) (hq : q ≠ 0)
    (hq' : q ≠ ⊤) (hN : ∀ v, eLpNorm F q (face Q.phase v θ) ≤ N) :
    eLpNorm F q (slabVolume Q.slab) ≤ ENNReal.ofReal (2*B*A) ^ (1/q.toReal) * N := by
  have h₀ : 0 < q.toReal := ENNReal.toReal_pos hq hq'
  have hm : Measurable fun p => ‖F p‖ₑ ^ q.toReal := hF.enorm.pow_const _
  have hA₀ : 0 ≤ A := (Q.phase.b_pos (p := ((0:ℝ),(0:Space))) (left_mem_Icc.mpr Q.pos.le)
    (mem_univ θ)).le.trans (hA 0 (left_mem_Icc.mpr Q.pos.le) 0)
  have hs (s : ℝ) : ∫⁻ p, ‖F p‖ₑ ^ q.toReal * ENNReal.ofReal (Q.slab.n p * Q.phase.b p θ)
      ∂face Q.phase s θ ≤ (Icc (-B) B).indicator (fun _ => ENNReal.ofReal A * N ^ q.toReal) s := by
    have hf := PhaseSlab.face_ae Q.phase (mem_univ θ) s
    by_cases hB : s ∈ Icc (-B) B
    · rw [indicator_of_mem hB]
      calc _ ≤ ∫⁻ p, ENNReal.ofReal A * ‖F p‖ₑ ^ q.toReal ∂face Q.phase s θ := by
            refine lintegral_mono_ae (hf.mono fun p hp => ?_)
            rw [mul_comm]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have hn := Q.lapse p.1 hp.1 p.2
            exact (mul_le_mul hn.2 (hA p.1 hp.1 p.2) (Q.phase.b_pos hp.1 (mem_univ θ)).le
              zero_le_one).trans_eq (one_mul A)
        _ = ENNReal.ofReal A * eLpNorm F q (face Q.phase s θ) ^ q.toReal := by
            rw [lintegral_const_mul _ hm,eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq',
              ← ENNReal.rpow_mul,one_div_mul_cancel h₀.ne',ENNReal.rpow_one]
        _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow (hN s) h₀.le) _
    · rw [indicator_of_notMem hB,nonpos_iff_eq_zero]
      refine lintegral_eq_zero_of_ae_eq_zero (hf.mono fun p hp => ?_)
      have hz : F p = 0 := by
        by_contra hn
        have h := hu p hp.1 hn
        rw [show Q.phase.u (p.1,p.2,θ) = s from hp.2] at h
        exact hB (abs_le.mp h)
      simp [hz,h₀]
  have h₁ : ∫⁻ p, ‖F p‖ₑ ^ q.toReal ∂slabVolume Q.slab ≤
      ENNReal.ofReal (2*B*A) * N ^ q.toReal := by
    rw [PhaseSlab.coarea_slab Q.phase (mem_univ θ) hm]
    refine (lintegral_mono hs).trans_eq ?_
    rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
      sub_neg_eq_add,← two_mul,mul_right_comm,← ENNReal.ofReal_mul hA₀,mul_comm A]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq']
  refine (ENNReal.rpow_le_rpow h₁ (one_div_nonneg.mpr h₀.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr h₀.le),← ENNReal.rpow_mul,
    mul_one_div_cancel h₀.ne',ENNReal.rpow_one]

/-- The slab over a ball has finite volume. -/
theorem volume_finite {r : ℝ} (hr : 0 ≤ r) :
    slabVolume Q.slab (Icc 0 S ×ˢ Metric.closedBall 0 r) < ⊤ := by
  have hm : MeasurableSet (Icc 0 S ×ˢ Metric.closedBall (0:Space) r) :=
    measurableSet_Icc.prod measurableSet_closedBall
  rw [← lintegral_indicator_one hm,PhaseSlab.lintegral_slabVolume Q.slab
    (measurable_one.indicator hm)]
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (8*Λ^(3/2:ℝ)*r^3))
    measurableSet_Icc fun t ht => ?_) ?_
  · refine le_trans (lintegral_mono (g := (Metric.closedBall (0:Space) r).indicator 1)
      fun x => ?_) ((lintegral_indicator_one measurableSet_closedBall).trans_le
        (Q.volume_ball_le ht hr))
    have ht' : t ∈ Icc 0 S := ht
    by_cases hx : x ∈ Metric.closedBall (0:Space) r
    · rw [indicator_of_mem (mk_mem_prod ht' hx),indicator_of_mem hx]
      simpa using (Q.lapse t ht' x).2
    · rw [indicator_of_notMem (fun h => hx (mem_prod.mp h).2),mul_zero]
      exact zero_le
  · change ∫⁻ _ in Icc 0 S, _ < ⊤
    rw [setLIntegral_const,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The fourth norm from the second and the sixth. -/
theorem four_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Measurable f)
    (h₂ : eLpNorm f 2 μ ≤ N) (h₆ : eLpNorm f 6 μ ≤ N) : eLpNorm f 4 μ ≤ N := by
  refine Lapse.eLpNorm_interpolate hf (θ := 3/4) (by constructor <;> norm_num) ?_ h₂ h₆
  have h : (4:ℝ≥0∞)⁻¹ = ENNReal.ofReal (4⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  rw [h,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp,
    ← ENNReal.ofReal_div_of_pos (by norm_num),← ENNReal.ofReal_div_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Curvature.Optical.MassiveShear.Comparison
