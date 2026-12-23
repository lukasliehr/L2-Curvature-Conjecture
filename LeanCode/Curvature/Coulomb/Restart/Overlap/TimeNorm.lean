import Curvature.Coulomb.Restart.Overlap.TimeStep
import Curvature.Coulomb.Window.DensityPaths
import Curvature.Sharp.Background.Measures

/-!
# The rotation to the old frame in L⁶

For Corollary `st:coulomb-restart:smooth-family:overlap`. The slice metrics are uniformly comparable
with the Euclidean metric. If `sup_τ ‖A₀(τ)‖₄ < ∞`, then Minkowski's inequality and
`|U(t) - 1| ≤ ∫_{s₀}^t |A₀(τ)| dτ` give `U(t) - 1 ∈ L⁴(dx)`. The rotation is bounded, so that
`U(t) - 1` belongs to `L⁶`, for `dx` and for the slice measure.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Connection.Temporal (SlabFrame shapeTrace)
open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)

local notation "I" => 𝓘(ℝ, X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The norms for `dx` and for the measure of a metric comparable with the Euclidean one. -/
theorem leaf_norm {g : BilinearField I X} (hg : IsRiemannian I g) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hc : MetricWeights.Comparable g Λ) {p : ℝ≥0∞} (hp : p ≠ ⊤) {W : Type*}
    [NormedAddCommGroup W] (f : X → W) :
    ENNReal.ofReal (Λ ^ (-(3:ℝ) / 2)) ^ (1 / p.toReal) * eLpNorm f p volume ≤
        eLpNorm f p (volumeMeasure hg) ∧
      eLpNorm f p (volumeMeasure hg) ≤
        ENNReal.ofReal (Λ ^ (3 / 2 : ℝ)) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have h := Window.density_norm hp (fun x => (coefficient_bounds hg hΛ hc x).2.1.1)
    (fun x => (coefficient_bounds hg hΛ hc x).2.1.2) f
  rwa [Window.densityMeasure, ← volume_density hg] at h

theorem third_exponent : ENNReal.ofReal (1 - (1 / 3 : ℝ)) / 4 + ENNReal.ofReal (1 / 3 : ℝ) / ⊤ =
    (6 : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.div_top, add_zero, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- A bounded continuous function of class `L⁴` is of class `L⁶`. -/
theorem bounded_six {W : Type*} [NormedAddCommGroup W] {f : X → W} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) {μ : Measure X} (h : eLpNorm f 4 μ < ⊤) : eLpNorm f 6 μ < ⊤ := by
  have ht : eLpNorm f ⊤ μ < ⊤ := by
    rw [eLpNorm_exponent_top]
    exact (eLpNormEssSup_le_of_ae_bound (.of_forall hM)).trans_lt ENNReal.ofReal_lt_top
  refine (Sequence.interpolation (μ := μ) (f := f) hf.norm.measurable (θ := 1 / 3)
    (by constructor <;> norm_num) third_exponent).trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht.ne

section Estimate

variable {J K : Time.Domain} {P : SlabMetric J} {hK : K.carrier ⊆ J.carrier}
    {E e : Fin 3 → Event → X} {a s t : ℝ} (hK' : K.carrier = Ico a s) (ht : t ∈ Ico a s)
    (hE : ∀ i, Slab.Smooth J.carrier (E i)) (hF : ∀ i, Leaf.Fermi P (Leaf.lift (E i)))
    (he : SlabFrame (shorter P hK) e) (hm : ∀ p ∈ (shorter P hK).slab,
      shapeTrace (shorter P hK) p = 0)
    (ho : ∀ r ∈ K.carrier, ∀ x,
      (transition P E e (r,x)).transpose * transition P E e (r,x) = 1)
    (hi : ∀ x, transition P E e (a,x) = 1)
    (hn : ∀ r ∈ K.carrier, ∀ x, 0 < P.n (r,x) ∧ P.n (r,x) ≤ 1)
include hE hF ho hi hn hK' ht

/-- Minkowski's inequality for `U(t) - 1` in `L⁴(dx)`. -/
theorem transition_four {N : ℝ≥0∞} (hN : ∀ r : K,
    eLpNorm (fun x : X => (he.setting hm).temporalA (r,x)) 4 volume ≤ N) :
    eLpNorm (fun x : X => transition P E e (t,x) - 1) 4 volume ≤
      N * volume (Ioc a t) := by
  let F : X × ℝ → ℝ≥0∞ := fun z => ‖(he.setting hm).temporalA (clamp hK' ht z.2, z.1)‖ₑ
  have hF' : Measurable F := by
    have h : Measurable fun z : X × ℝ =>
        ENNReal.ofReal ‖(he.setting hm).temporalA (clamp hK' ht z.2, z.1)‖ :=
      (ENNReal.continuous_ofReal.comp ((temporal_continuous he hm).comp
        (((clamp_continuous hK' ht).comp continuous_snd).prodMk continuous_fst)).norm).measurable
    have hF₀ : F = fun z => ENNReal.ofReal ‖(he.setting hm).temporalA (clamp hK' ht z.2, z.1)‖ :=
      funext fun z => (ofReal_norm _).symm
    rwa [hF₀]
  have h₁ (x : X) : ‖transition P E e (t,x) - 1‖ₑ ≤ ‖∫⁻ u in Ioc a t, F (x,u)‖ₑ := by
    let β : ℝ → ℝ := fun u => ‖(he.setting hm).temporalA (clamp hK' ht u, x)‖
    have hβ : Continuous β := ((temporal_continuous he hm).comp
      ((clamp_continuous hK' ht).prodMk continuous_const)).norm
    have h := transition_le hK' ht hE hF he hm ho hi hn x
    rw [intervalIntegral.integral_of_le ht.1] at h
    have h₂ := ENNReal.ofReal_le_ofReal h
    rw [ofReal_norm, ofReal_integral_eq_lintegral_ofReal
      (hβ.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (.of_forall fun _ => norm_nonneg _)] at h₂
    refine h₂.trans (le_of_eq (lintegral_congr fun u => ?_))
    exact ofReal_norm _
  refine (eLpNorm_mono_enorm h₁).trans ((Sharp.Background.minkowski (by norm_num) (by simp)
    hF').trans ((lintegral_mono fun u => ?_).trans_eq (setLIntegral_const _ _)))
  exact (eLpNorm_enorm _).trans_le (hN (clamp hK' ht u))

/-- The rotation `U(t)` from the Fermi frame to the old frame satisfies `U(t) - 1 ∈ L⁶`. -/
theorem transition_six {Λ : ℝ} (hΛ : 1 ≤ Λ) (hg : ∀ r : K, IsRiemannian I fun x => P.h (r.val,x))
    (hc : ∀ r : K, MetricWeights.Comparable (fun x : X => P.h (r.val,x)) Λ)
    (hU : Continuous fun x : X => transition P E e (t,x))
    (hA : ⨆ r : K, eLpNorm (fun x : X => (he.setting hm).temporalA (r,x)) 4
      (volumeMeasure (hg r)) < ⊤) (r : K) :
    eLpNorm (fun x : X => transition P E e (t,x) - 1) 6 (volumeMeasure (hg r)) < ⊤ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Λ ^ (-(3:ℝ) / 2)) ^ (1 / (4 : ℝ≥0∞).toReal)
  have hc₀ : ENNReal.ofReal (Λ ^ (-(3:ℝ) / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hΛ) _)).ne'
  have h₀ : c ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc₀) ENNReal.ofReal_ne_top).ne'
  have h₁ : c ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  have hN (r : K) : eLpNorm (fun x : X => (he.setting hm).temporalA (r,x)) 4 volume ≤
      c⁻¹ * ⨆ r : K, eLpNorm (fun x : X => (he.setting hm).temporalA (r,x)) 4
        (volumeMeasure (hg r)) :=
    (ENNReal.mul_le_iff_le_inv h₀ h₁).mp (((leaf_norm (hg r) hΛ (hc r) (by simp) _).1).trans
      (le_iSup (fun r : K => eLpNorm (fun x : X => (he.setting hm).temporalA (r,x)) 4
        (volumeMeasure (hg r))) r))
  have h₄ : eLpNorm (fun x : X => transition P E e (t,x) - 1) 4 volume < ⊤ :=
    (transition_four hK' ht hE hF he hm ho hi hn hN).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h₀)) hA)
        measure_Ioc_lt_top)
  have hb (x : X) : ‖transition P E e (t,x) - 1‖ ≤ 2 * ‖(1 : Mat₃)‖ := by
    have h := InitialFrame.norm_rotation_mul (ho t (hK' ▸ ht) x) 1
    rw [mul_one] at h
    refine (norm_sub_le _ _).trans_eq ?_
    rw [h, two_mul]
  have h₆ := bounded_six (hU.sub continuous_const) hb h₄
  refine ((leaf_norm (hg r) hΛ (hc r) (by simp) _).2).trans_lt (ENNReal.mul_lt_top ?_ h₆)
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

end Estimate

end Curvature.Coulomb.Overlap
