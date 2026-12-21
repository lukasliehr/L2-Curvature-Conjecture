import Curvature.Analysis.CompactParameter
import Curvature.Green.LogLapse.Energy.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variation and removal of the compact kinetic cutoff

The growth estimate allows zero energy at any time. First regularize
the square root, then let its regularization decrease to zero. A
separate lower semicontinuity argument removes the cutoff without
assuming finiteness of the final second norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.ClassicalLapse.Kinetic

variable {a d : ℝ}

/-- The differential inequality for the squared norm implies the
sharp linear bound, including at the endpoints. -/
theorem growth {E G : ℝ → ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hE : ∀ t ∈ Icc 0 d, 0 ≤ E t)
    (hG : ∀ t ∈ Icc 0 d, HasDerivWithinAt E (G t) (Icc 0 d) t)
    (hb : ∀ t ∈ Icc 0 d, |G t| ≤ 2 * √(E t) * a) :
    √(E d) ≤ √(E 0) + d*a := by
  have he (ε : ℝ) (hε : 0 < ε) : √(E d + ε) - √(E 0 + ε) ≤ d*a := by
    have hh (t) (ht : t ∈ Icc 0 d) : 0 < E t + ε := add_pos_of_nonneg_of_pos (hE t ht) hε
    have hs (t) (ht : t ∈ Icc 0 d) :
        HasDerivWithinAt (fun s => √(E s + ε)) (G t / (2 * √(E t + ε))) (Icc 0 d) t :=
      ((hG t ht).add_const ε).sqrt (hh t ht).ne'
    have h₁ (t) (ht : t ∈ Icc 0 d) : ‖G t / (2 * √(E t + ε))‖ ≤ a := by
      have hp := Real.sqrt_pos.mpr (hh t ht)
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 2 * √(E t + ε) by positivity),
        div_le_iff₀ (by positivity),mul_comm a]
      exact (hb t ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le))
          (by norm_num)) ha)
    have h := (convex_Icc 0 d).norm_image_sub_le_of_norm_hasDerivWithin_le hs h₁
      (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd)
    rw [sub_zero,Real.norm_of_nonneg hd,mul_comm a] at h
    exact (Real.le_norm_self _).trans h
  have ht (t : ℝ) : Tendsto (fun ε => √(E t + ε)) (𝓝[>] (0:ℝ)) (𝓝 √(E t)) := by
    have hlim : Tendsto (fun ε : ℝ => E t + ε) (𝓝[>] (0:ℝ)) (𝓝 (E t)) :=
      by simpa using
        ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_add (E t))
    exact hlim.sqrt
  exact sub_le_iff_le_add'.mp (le_of_tendsto ((ht d).sub (ht 0))
    (eventually_mem_nhdsWithin.mono he))

section Compact

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [T2Space Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {η : Y → ℝ} {f g : ℝ → Y → ℝ}

def energy (μ : Measure Y) (η : Y → ℝ) (f : ℝ → Y → ℝ) (s : ℝ) :=
  ∫ x, (η x ^ 2 * f s x) ^ 2 ∂μ

theorem variation (hη : Continuous η) (hk : HasCompactSupport η)
    (hf : ContinuousOn (fun z : ℝ × Y => f z.1 z.2 ^ 2) (Icc 0 d ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 d ×ˢ univ))
    (hd : ∀ t ∈ Icc 0 d, ∀ x, HasDerivWithinAt (fun s => f s x ^ 2) (g t x) (Icc 0 d) t)
    {t : ℝ} (ht : t ∈ Icc 0 d) :
    HasDerivWithinAt (energy μ η f) (∫ x, η x ^ 4 * g t x ∂μ) (Icc 0 d) t := by
  let K := tsupport η
  let F := fun s x => η x ^ 4 * f s x ^ 2
  let G := fun s x => η x ^ 4 * g s x
  have hu : Icc (0:ℝ) d ×ˢ K ⊆ Icc (0:ℝ) d ×ˢ (univ : Set Y) :=
    prod_mono Subset.rfl (subset_univ _)
  have hc : ContinuousOn (fun z : ℝ × Y => η z.2 ^ 4) (Icc 0 d ×ˢ K) :=
    ((hη.comp continuous_snd).pow 4).continuousOn
  have hh := hasDerivWithinAt_setIntegral_compact (μ := μ) (f := F) (g := G)
    (convex_Icc _ _) hk (hc.mul (hf.mono hu)) (hc.mul (hg.mono hu))
    (fun s hs x _ => (hd s hs x).const_mul _) ht
  have he : energy μ η f = fun s => ∫ x in K, F s x ∂μ := by
    funext s
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp only [F,image_eq_zero_of_notMem_tsupport hx,zero_pow (by decide : 4 ≠ 0),zero_mul])]
    exact integral_congr_ae (.of_forall fun x => by unfold F; ring)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp only [G,image_eq_zero_of_notMem_tsupport hx,zero_pow (by decide : 4 ≠ 0),zero_mul])] at hh
  rw [he]
  exact hh

end Compact

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

theorem root_eq {f : Y → ℝ} (hf : MemLp f 2 μ) :
    √(∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal := by
  have h := congrArg ENNReal.toReal (Green.LogLapse.norm_sq_eq hf)
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] at h
  rw [← h,Real.sqrt_sq ENNReal.toReal_nonneg]

theorem remove {η : ℕ → Y → ℝ} {f : Y → ℝ} {B : ℕ → ℝ}
    (hm : ∀ j, AEStronglyMeasurable (fun x => η j x ^ 2 * f x) μ)
    (he : ∀ x, ∀ᶠ j in atTop, η j x = 1)
    (hb : ∀ j, eLpNorm (fun x => η j x ^ 2 * f x) 2 μ ≤ ENNReal.ofReal (B j))
    (ht : Tendsto B atTop (𝓝 a)) : eLpNorm f 2 μ ≤ ENNReal.ofReal a := by
  have hl (x) : Tendsto (fun j => η j x ^ 2 * f x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he x] with j hj
    rw [hj,one_pow,one_mul]
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hm f (.of_forall hl)).trans
    ((liminf_le_liminf (.of_forall hb)).trans_eq (ENNReal.tendsto_ofReal ht).liminf_eq)

end Curvature.ClassicalLapse.Kinetic
