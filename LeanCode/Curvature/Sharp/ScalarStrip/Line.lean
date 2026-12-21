import Curvature.Optical.Lapse.Interval
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar increments and averaging on a coordinate line

Part 8, `st:fm057-1:scalar-strip`. Derivatives are imposed only in
the interior. A regularized square root gives the increment estimate
through zeros. For the sixth norm use a separate fourth-power test.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Sharp.ScalarStrip

variable {a b s t : ℝ} {h Z d : ℝ → ℝ}

private theorem increment_le {f g D : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ u ∈ Ioo a b, HasDerivAt f (g u) u)
    (hD : ContinuousOn D (Icc a b)) (he : ∀ u ∈ Ioo a b, |g u| ≤ D u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |f t - f s| ≤ ∫ u in Icc a b, D u := by
  obtain ⟨hi,h⟩ := Optical.Lapse.interval_ftc hf hg hd hs.1 hst ht.2
  rw [h,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hsub := Icc_subset_Icc hs.1 ht.2
  refine (setIntegral_mono_set hg.integrableOn_Icc.norm
    (.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx => hsub hx)).trans ?_
  refine integral_mono_ae hg.integrableOn_Icc.norm hD.integrableOn_Icc ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact he u hu

theorem absolute_increment {f g D : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ u ∈ Ioo a b, HasDerivAt f (g u) u)
    (hD : ContinuousOn D (Icc a b)) (he : ∀ u ∈ Ioo a b, |g u| ≤ D u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |f t - f s| ≤ ∫ u in Icc a b, D u := by
  rcases le_total s t with h|h
  · exact increment_le hf hg hd hD he hs ht h
  rw [abs_sub_comm]
  exact increment_le hf hg hd hD he ht hs h

structure Line (a b : ℝ) (h Z d : ℝ → ℝ) : Prop where
  continuous : ContinuousOn h (Icc a b)
  control : ContinuousOn Z (Icc a b)
  jet : ContinuousOn d (Icc a b)
  nonneg : ∀ u ∈ Icc a b, 0 ≤ h u
  control_nonneg : ∀ u ∈ Icc a b, 0 ≤ Z u
  deriv : ∀ u ∈ Ioo a b, HasDerivAt (fun v => h v ^ 2) (d u) u
  bound : ∀ u ∈ Ioo a b, |d u| ≤ 2*h u*Z u

namespace Line

variable (H : Line a b h Z d)
include H

theorem increment (hab : a ≤ b) : |h b - h a| ≤ ∫ u in Icc a b, Z u := by
  have he (ε : ℝ) (hε : 0 < ε) :
      |√(h b ^ 2+ε) - √(h a ^ 2+ε)| ≤ ∫ u in Icc a b, Z u := by
    let y := fun u => √(h u ^ 2+ε)
    have hc : ContinuousOn y (Icc a b) := ((H.continuous.pow 2).add continuousOn_const).sqrt
    have hp (u) : 0 < y u := Real.sqrt_pos.mpr (by positivity)
    have hd : ContinuousOn (fun u => d u / (2 * y u)) (Icc a b) :=
      H.jet.div (continuousOn_const.mul hc) (fun u _ => (mul_pos (by norm_num) (hp u)).ne')
    refine absolute_increment (f := y) (s := a) (t := b) hc hd (fun u hu => ((H.deriv u hu).add_const ε).sqrt
      (by positivity)) H.control ?_ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    intro u hu
    have hy : h u ≤ y u := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hε.le)
    have hz := H.control_nonneg u (Ioo_subset_Icc_self hu)
    have hh := hp u
    rw [abs_div,abs_of_pos (by positivity : 0 < 2 * y u),div_le_iff₀ (by positivity),mul_comm (Z u)]
    exact (H.bound u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by norm_num)) hz)
  have ht (x : ℝ) (hx : x ∈ Icc a b) :
      Tendsto (fun ε => √(h x ^ 2+ε)) (𝓝[>] (0:ℝ)) (𝓝 (h x)) := by
    have hy : Tendsto (fun ε => h x ^ 2 + ε) (𝓝[>] (0:ℝ)) (𝓝 (h x ^ 2)) := by
      simpa only [add_zero,id_eq] using
        (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_add (h x ^ 2)
    have hz := hy.sqrt
    rw [Real.sqrt_sq (H.nonneg x hx)] at hz
    exact hz
  exact le_of_tendsto (((ht b (right_mem_Icc.mpr hab)).sub
    (ht a (left_mem_Icc.mpr hab))).abs) (eventually_mem_nhdsWithin.mono he)

theorem fourth_increment (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |h t ^ 4 - h s ^ 4| ≤ ∫ u in Icc a b, 4*h u ^ 3*Z u := by
  have hc : ContinuousOn (fun u => 2 * (h u ^ 2) * d u) (Icc a b) :=
    (continuousOn_const.mul (H.continuous.pow 2)).mul H.jet
  have hd (u) (hu : u ∈ Ioo a b) :
      HasDerivAt (fun v => h v ^ 4) (2 * h u ^ 2 * d u) u := by
    have h' := (H.deriv u hu).fun_pow 2
    simpa only [show (4:ℕ) = 2*2 from rfl,← pow_mul,Nat.cast_ofNat,Nat.reduceSub,
      pow_one] using h'
  refine absolute_increment (H.continuous.pow 4) hc hd
    ((continuousOn_const.mul (H.continuous.pow 3)).mul H.control) ?_ hs ht
  intro u hu
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*h u^2)]
  exact (mul_le_mul_of_nonneg_left (H.bound u hu) (by positivity : 0 ≤ 2*h u^2)).trans_eq (by ring)

theorem fourth (hab : 1 ≤ b-a) (ht : t ∈ Icc a b) :
    h t ^ 4 ≤ ∫ u in Icc a b, h u ^ 4 + 4*h u ^ 3*Z u := by
  let I := ∫ u in Icc a b, 4*h u ^ 3*Z u
  have hh : IntegrableOn (fun u => h u ^ 4) (Icc a b) := (H.continuous.pow 4).integrableOn_Icc
  have hi : IntegrableOn (fun u => 4*h u ^ 3*Z u) (Icc a b) :=
    ((continuousOn_const.mul (H.continuous.pow 3)).mul H.control).integrableOn_Icc
  rw [integral_add hh hi,← sub_le_iff_le_add]
  rcases le_total (h t ^ 4 - I) 0 with he|he
  · exact he.trans (integral_nonneg (fun _ => by positivity))
  have hl (u) (hu : u ∈ Icc a b) : h t ^ 4 - I ≤ h u ^ 4 := by
    have h' := (le_abs_self _).trans (H.fourth_increment hu ht)
    exact sub_le_comm.mp h'
  have hg := setIntegral_mono_on (f := fun _ => h t ^ 4 - I) (integrableOn_const measure_Icc_lt_top.ne)
    hh measurableSet_Icc hl
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith : a ≤ b)] at hg
  exact (le_mul_of_one_le_left he hab).trans hg

end Line
end Curvature.Sharp.ScalarStrip
