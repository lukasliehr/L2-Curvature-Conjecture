import Curvature.AngularCutoff.Interval
import Curvature.Optical.CapProducts.RayTransport.Estimate

/-!
# One scalar integration on each centre ray

For Theorem `st:a19-cap-products:ray`. Let `u, v ≥ 0` be continuous along the rays up to the ends
with `(u²)' = w` in the interior and `|w| ≤ 2uv`. At the maximum m of u the integral of the
derivative gives `m² ≤ m(u(0) + 2∫v)`. The `L²(dz)` triangle inequality and the comparison of the
initial densities then bound the ray norm of u by the initial norm of u and the source norm of v.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open Buffer Buffer.BufferSlab

section Real

variable {S : ℝ} {u v w : ℝ → ℝ}

/-- The maximum of a function with `|(u²)'| ≤ 2uv` on a closed interval. -/
theorem maximum_bound (hS : 0 ≤ S) (hu : ContinuousOn u (Icc 0 S)) (hv : ContinuousOn v (Icc 0 S))
    (hw : ContinuousOn w (Icc 0 S)) (h0 : ∀ t, 0 ≤ u t) (h1 : ∀ t, 0 ≤ v t)
    (hb : ∀ t ∈ Icc 0 S, |w t| ≤ 2 * (v t * u t))
    (hd : ∀ t ∈ Ioo 0 S, HasDerivAt (fun s => u s ^ 2) (w t) t) {t : ℝ} (ht : t ∈ Icc 0 S) :
    u t ≤ u 0 + 2 * ∫ s in (0:ℝ)..S, v s := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS) hu
  have hm := isMaxOn_iff.mp hm
  refine (hm t ht).trans ?_
  have hsub : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  obtain ⟨e1,e2,-⟩ := AngularCutoff.interval hs.1 ((hu.pow 2).mono hsub) (hw.mono hsub)
    fun r hr => hd r ⟨hr.1,hr.2.trans_le hs.2⟩
  have hvi : IntervalIntegrable v volume 0 S :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hS])
  have hvs : IntervalIntegrable v volume 0 s :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hs.1]; exact hv.mono hsub)
  have hws : IntervalIntegrable (fun r => ‖w r‖) volume 0 s :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hs.1]; exact (hw.mono hsub).norm)
  have hI : ∫ r in (0:ℝ)..s, v r ≤ ∫ r in (0:ℝ)..S, v r :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (Eventually.of_forall h1) hvi
  have hI0 : 0 ≤ ∫ r in (0:ℝ)..S, v r := intervalIntegral.integral_nonneg hS fun r _ => h1 r
  have h2 : ∫ r in (0:ℝ)..s, ‖w r‖ ≤ ∫ r in (0:ℝ)..s, 2 * u s * v r := by
    refine intervalIntegral.integral_mono_on hs.1 hws (hvs.const_mul _) fun r hr => ?_
    have a1 := hb r (hsub hr)
    have a2 := mul_le_mul_of_nonneg_left (hm r (hsub hr)) (h1 r)
    rw [Real.norm_eq_abs]
    linarith
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 : u s ^ 2 - u 0 ^ 2 ≤ 2 * u s * ∫ r in (0:ℝ)..S, v r :=
    ((le_abs_self _).trans (e2.trans h2)).trans
      (mul_le_mul_of_nonneg_left hI (mul_nonneg zero_le_two (h0 s)))
  have h4 : u 0 ≤ u s := hm 0 (left_mem_Icc.mpr hS)
  rcases (h0 s).eq_or_lt with h5 | h5
  · rw [← h5]
    exact add_nonneg (h0 0) (mul_nonneg zero_le_two hI0)
  · refine le_of_mul_le_mul_left ?_ h5
    nlinarith [mul_le_mul_of_nonneg_right h4 (h0 0)]

end Real

section Labels

variable {S Λ₀ : ℝ} {B : BufferSlab S Λ₀} {ν : Sphere} {F G : ℝ × Space → ℝ≥0∞}

theorem ray_one (F : ℝ × Space → ℝ≥0∞) (x₀ : Space) :
    eLpNorm (fun t => F (B.rayPoint ν x₀ t)) 1 (volume.restrict (Icc 0 S)) =
      ∫⁻ t in Icc 0 S, F (B.rayPoint ν x₀ (projIcc 0 S B.pos.le t)) := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  change F (B.rayPoint ν x₀ t) = F (B.rayPoint ν x₀ (projIcc 0 S B.pos.le t))
  rw [projIcc_of_mem B.pos.le ht]

/-- The time integrals along the rays are Borel functions of the initial point. -/
theorem ray_one_measurable (hB : B.Charts 2) (hF : Measurable F) : Measurable fun x₀ : Space =>
    eLpNorm (fun t => F (B.rayPoint ν x₀ t)) 1 (volume.restrict (Icc 0 S)) := by
  simp only [ray_one]
  exact (hF.comp hB.ray_continuous.measurable).lintegral_prod_left'

/-- The triangle inequality for the source norm of Borel lengths. -/
theorem srcNorm_add (hB : B.Charts 2) (hF : Measurable ((region S).restrict F))
    (hG : Measurable ((region S).restrict G)) :
    B.srcNorm ν (fun p => F p + G p) ≤ B.srcNorm ν F + B.srcNorm ν G := by
  obtain ⟨F',hF',eF,-⟩ := slab_extension B hF
  obtain ⟨G',hG',eG,-⟩ := slab_extension B hG
  have h1 : B.srcNorm ν (fun p => F p + G p) = B.srcNorm ν (fun p => F' p + G' p) :=
    rayMixed_congr (fun p hp => by rw [eF p hp,eG p hp]) 2 1
  have h2 : B.srcNorm ν F' = B.srcNorm ν F := rayMixed_congr eF 2 1
  have h3 : B.srcNorm ν G' = B.srcNorm ν G := rayMixed_congr eG 2 1
  rw [h1,← h2,← h3]
  refine le_trans (eLpNorm_mono_enorm fun z => ?_) (eLpNorm_add_le
    ((ray_one_measurable hB hF').comp measurable_snd).aestronglyMeasurable
    ((ray_one_measurable hB hG').comp measurable_snd).aestronglyMeasurable one_le_two)
  exact eLpNorm_add_le (hB.ray_aemeasurable hF' z.2).aestronglyMeasurable
    (hB.ray_aemeasurable hG' z.2).aestronglyMeasurable le_rfl

end Labels

section Rays

variable {q : FixedChoices} {S η : ℝ} (D : FixedInput q S η) (ν : Sphere) {u v w : ℝ × Space → ℝ}

theorem ray_continuousOn (x₀ : Space) : ContinuousOn (D.rayPoint ν x₀) (Icc 0 S) :=
  fun t ht => ((D.charts.rayPoint_spec (ν := ν) x₀).2.2 t ht).continuousWithinAt

/-- The essential supremum along one ray. -/
theorem ray_maximum (hu : ContinuousOn u (region S)) (hv : ContinuousOn v (region S))
    (hw : ContinuousOn w (region S)) (h0 : ∀ p, 0 ≤ u p) (h1 : ∀ p, 0 ≤ v p)
    (hb : ∀ p ∈ region S, |w p| ≤ 2 * (v p * u p)) (x₀ : Space)
    (hd : ∀ t ∈ Ioo 0 S, HasDerivAt (fun s => u (D.rayPoint ν x₀ s) ^ 2)
      (w (D.rayPoint ν x₀ t)) t) :
    eLpNorm (fun t => ENNReal.ofReal (u (D.rayPoint ν x₀ t))) ⊤ (volume.restrict (Icc 0 S)) ≤
      ENNReal.ofReal (u (0,x₀)) +
        (eLpNorm (fun t => ENNReal.ofReal (v (D.rayPoint ν x₀ t))) 1 (volume.restrict (Icc 0 S)) +
          eLpNorm (fun t => ENNReal.ofReal (v (D.rayPoint ν x₀ t))) 1
            (volume.restrict (Icc 0 S))) := by
  have hr := ray_continuousOn D ν x₀
  have hm : MapsTo (D.rayPoint ν x₀) (Icc 0 S) (region S) := fun t ht => ⟨ht,mem_univ _⟩
  have hv' := hv.comp hr hm
  have hi : IntegrableOn (fun t => v (D.rayPoint ν x₀ t)) (Icc 0 S) volume :=
    hv'.integrableOn_compact isCompact_Icc
  have h2 : eLpNorm (fun t => ENNReal.ofReal (v (D.rayPoint ν x₀ t))) 1
      (volume.restrict (Icc 0 S)) =
        ENNReal.ofReal (∫ t in (0:ℝ)..S, v (D.rayPoint ν x₀ t)) := by
    rw [eLpNorm_one_eq_lintegral_enorm,intervalIntegral.integral_of_le D.pos.le,
      ← integral_Icc_eq_integral_Ioc,ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun t => h1 _)]
    rfl
  have h3 : 0 ≤ ∫ t in (0:ℝ)..S, v (D.rayPoint ν x₀ t) :=
    intervalIntegral.integral_nonneg D.pos.le fun t _ => h1 _
  rw [h2,← ENNReal.ofReal_add h3 h3,← ENNReal.ofReal_add (h0 _) (add_nonneg h3 h3),
    eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h4 := maximum_bound D.pos.le (hu.comp hr hm) hv' (hw.comp hr hm) (fun _ => h0 _)
    (fun _ => h1 _) (fun t ht => hb _ (hm ht)) hd ht
  rw [enorm_eq_self]
  refine ENNReal.ofReal_le_ofReal (h4.trans_eq ?_)
  simp only [Function.comp_apply,(D.charts.rayPoint_spec (ν := ν) x₀).1]
  ring

/-- The ray norm is bounded by the initial norm and twice the source norm. -/
theorem ray_bound (hu : ContinuousOn u (region S)) (hv : ContinuousOn v (region S))
    (hw : ContinuousOn w (region S)) (h0 : ∀ p, 0 ≤ u p) (h1 : ∀ p, 0 ≤ v p)
    (hb : ∀ p ∈ region S, |w p| ≤ 2 * (v p * u p))
    (hd : ∀ x₀, ∀ t ∈ Ioo 0 S, HasDerivAt (fun s => u (D.rayPoint ν x₀ s) ^ 2)
      (w (D.rayPoint ν x₀ t)) t) :
    D.rayNorm ν (fun p => ENNReal.ofReal (u p)) ≤ ENNReal.ofReal (√bMinus)⁻¹ *
      eLpNorm (fun x => ENNReal.ofReal (u (0,x))) 2 (PhaseSlab.sliceVolume D.slab 0) +
        (D.srcNorm ν (fun p => ENNReal.ofReal (v p)) +
          D.srcNorm ν fun p => ENNReal.ofReal (v p)) := by
  obtain ⟨V,hV,eV,-⟩ := slab_extension D.toBufferSlab (ofReal_measurable hv)
  let μ : Measure (ℝ × Space) := D.rayMeasure ν
  let G (x : Space) : ℝ≥0∞ := ENNReal.ofReal (u (0,x))
  let a (z : ℝ × Space) : ℝ≥0∞ := G z.2
  let b (z : ℝ × Space) : ℝ≥0∞ :=
    eLpNorm (fun t => V (D.rayPoint ν z.2 t)) 1 (volume.restrict (Icc 0 S))
  have hG : Measurable G := by
    have h3 : Continuous fun x : Space => u (0,x) :=
      hu.comp_continuous (by fun_prop) fun x => ⟨left_mem_Icc.mpr D.pos.le,mem_univ x⟩
    exact (ENNReal.continuous_ofReal.comp h3).measurable
  have ha : AEStronglyMeasurable a μ := (hG.comp measurable_snd).aestronglyMeasurable
  have hb' : AEStronglyMeasurable b μ :=
    ((ray_one_measurable (ν := ν) D.charts hV).comp measurable_snd).aestronglyMeasurable
  have hs : eLpNorm b 2 μ = D.srcNorm ν fun p => ENNReal.ofReal (v p) :=
    rayMixed_congr (B := D.toBufferSlab) (ν := ν) eV 2 1
  have h5 (z : ℝ × Space) : eLpNorm (fun t => ENNReal.ofReal (u (D.rayPoint ν z.2 t))) ⊤
      (volume.restrict (Icc 0 S)) ≤ (a + (b + b)) z := by
    have e : b z = eLpNorm (fun t => ENNReal.ofReal (v (D.rayPoint ν z.2 t))) 1
        (volume.restrict (Icc 0 S)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using eV _ ht
    refine (ray_maximum D ν hu hv hw h0 h1 hb z.2 (hd z.2)).trans_eq ?_
    rw [Pi.add_apply,Pi.add_apply,e]
  have h6 : D.rayNorm ν (fun p => ENNReal.ofReal (u p)) ≤ eLpNorm (a + (b + b)) 2 μ :=
    eLpNorm_mono_enorm h5
  have h7 : eLpNorm (a + (b + b)) 2 μ ≤ eLpNorm a 2 μ + eLpNorm (b + b) 2 μ :=
    eLpNorm_add_le ha (hb'.add hb') one_le_two
  have h8 : eLpNorm (b + b) 2 μ ≤ eLpNorm b 2 μ + eLpNorm b 2 μ :=
    eLpNorm_add_le hb' hb' one_le_two
  have h9 : eLpNorm a 2 μ ≤ ENNReal.ofReal (√bMinus)⁻¹ *
      eLpNorm G 2 (PhaseSlab.sliceVolume D.slab 0) := D.initial_norm ν hG
  rw [hs] at h8
  exact h6.trans (h7.trans (add_le_add h9 h8))

end Rays

end Curvature.Optical.CapProducts
