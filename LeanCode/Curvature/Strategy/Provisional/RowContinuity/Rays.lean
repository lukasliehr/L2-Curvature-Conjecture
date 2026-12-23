import Curvature.Aggregation.PrefixData.Coefficients
import Curvature.Strategy.Provisional.Rows
import Curvature.Strategy.Provisional.RowContinuity.Transport

/-!
# Increments of the trace and the null lapse along the rays

For `st:fd152-4:row-continuity`. On a ray with `b ≤ 2` on `[0,r]` the increments from time zero obey
`|τ(t)-τ(0)| ≤ (X+Y)²` and `|b(t)-b(0)| ≤ 2Y` with the norms `X, Y` of `χ, d` in `L²([0,r],dt)`.
With a pointwise bound `M ≥ 1` of the coefficients the common modulus of both functions is
`2M²|t-t'|`, and so is the modulus of the running pointwise suprema.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.RowContinuity

/-! ### Functions of one real variable -/

/-- The square of an `L²` norm. -/
theorem sq_norm {X : Type*} [MeasurableSpace X] (f : X → ℝ) (μ : Measure X) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal |f x| ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num [Real.enorm_eq_ofReal_abs]

/-- The increment from the initial point is at most the integral of a bound of the derivative. -/
theorem increment_le {f f' g : ℝ → ℝ} {r t : ℝ} (ht : t ∈ Icc 0 r)
    (hf : ∀ s ∈ Icc 0 r, HasDerivWithinAt f (f' s) (Icc 0 r) s) (hc : ContinuousOn f' (Icc 0 r))
    (hg : ∀ s ∈ Icc 0 r, |f' s| ≤ g s) :
    ENNReal.ofReal |f t - f 0| ≤ ∫⁻ s in Icc 0 r, ENNReal.ofReal (g s) := by
  have hs : Icc 0 t ⊆ Icc 0 r := Icc_subset_Icc_right ht.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs' => (hf s (hs hs')).continuousWithinAt.mono hs)
    (fun s hs' => (hf s (hs (Ioo_subset_Icc_self hs'))).hasDerivAt
      (Icc_mem_nhds hs'.1 (hs'.2.trans_le ht.2)))
    ((hc.mono hs).intervalIntegrable_of_Icc ht.1)
  rw [← he,intervalIntegral.integral_of_le ht.1,← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine (lintegral_mono_set (Ioc_subset_Icc_self.trans hs)).trans ?_
  refine setLIntegral_mono' measurableSet_Icc fun s hs' => ?_
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hg s hs')

/-- On an interval of length at most one the `L¹` norm is at most the `L²` norm. -/
theorem integral_le_norm {f : ℝ → ℝ} {r : ℝ} (hr : r ≤ 1) (hf : ContinuousOn f (Icc 0 r)) :
    ∫⁻ s in Icc 0 r, ENNReal.ofReal |f s| ≤ eLpNorm f 2 (volume.restrict (Icc 0 r)) := by
  have hm : AEStronglyMeasurable f (volume.restrict (Icc 0 r)) :=
    hf.aestronglyMeasurable measurableSet_Icc
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  simp only [Real.enorm_eq_ofReal_abs] at h
  refine h.trans ((mul_le_mul_right (ENNReal.rpow_le_one ?_ (by norm_num)) _).trans_eq (mul_one _))
  rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  exact ENNReal.ofReal_le_one.mpr hr

/-- A bounded function has `L²` norm at most `M√Δ` over an interval of length `Δ`. -/
theorem norm_interval {f : ℝ → ℝ} {r r' M : ℝ} (h : r ≤ r') (hM : 0 ≤ M)
    (hf : ∀ s ∈ Icc r r', |f s| ≤ M) :
    eLpNorm f 2 (volume.restrict (Icc r r')) ≤ ENNReal.ofReal (M*√(r'-r)) := by
  have hb : ∀ᵐ s ∂volume.restrict (Icc r r'), ‖f s‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hf s hs
  refine (eLpNorm_le_of_ae_bound hb).trans_eq ?_
  rw [Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.ofReal_mul hM,mul_comm,
    Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr h) (by norm_num)]
  norm_num

/-- The `L²` norm over `[0,r']` is at most the sum of the norms over `[0,r]` and `[r,r']`. -/
theorem norm_append (f : ℝ → ℝ) {r r' : ℝ} (h0 : 0 ≤ r) (h : r ≤ r') :
    eLpNorm f 2 (volume.restrict (Icc 0 r')) ≤ eLpNorm f 2 (volume.restrict (Icc 0 r)) +
      eLpNorm f 2 (volume.restrict (Icc r r')) := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  rw [← Icc_union_Icc_eq_Icc h0 h]
  exact (ENNReal.rpow_le_rpow (lintegral_union_le _ _ _) (by norm_num)).trans
    (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

/-! ### The two functions on a ray -/

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum joint_d)
open Aggregation.PrefixData (chi_joint defect_joint joint_length)
open Optical
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (tau joint_slab joint_tau smooth_continuousOn)

variable {S Λ : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {c r r' : ℝ} {γ : ℝ → Space}

/-- A continuous function of the slab is continuous along a ray. -/
theorem ray_continuousOn (hγ : IsRay T σ θ c γ) {f : Event → ℝ}
    (hf : ContinuousOn f (Icc 0 S ×ˢ univ)) : ContinuousOn (fun t => f (t,γ t)) (Icc 0 S) :=
  hf.comp (continuousOn_id.prodMk fun t ht => (hγ.velocity t ht).continuousWithinAt)
    fun _ ht => ⟨ht,mem_univ _⟩

/-- The trace, the null lapse, the defect and the lapse are continuous on the closed slab. -/
theorem continuous_scalars (T : TransportedDatum S) (σ : Sign) (θ : Sphere) :
    ContinuousOn (fun p => tau (T.phase σ) p θ) (Icc 0 S ×ˢ univ) ∧
      ContinuousOn (fun p => T.b σ p θ) (Icc 0 S ×ˢ univ) ∧
        ContinuousOn (fun p => ((T.phase σ).jet p θ).d) (Icc 0 S ×ˢ univ) ∧
          ContinuousOn T.slab.n (Icc 0 S ×ˢ univ) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hs : (Icc 0 S ×ˢ univ : Set Event) ⊆
      Optical.PhaseSlab.space (Time.Domain.closedInterval T.pos) Space :=
    fun p hp => ⟨hp.1,mem_univ _⟩
  refine ⟨(smooth_continuousOn (joint_slab (joint_tau (P := T.phase σ)) hθ)).mono hs,?_,
    (smooth_continuousOn (joint_slab (joint_d (P := T.phase σ)) hθ)).mono hs,
      (slab_lapse_smooth T).smooth.continuousOn⟩
  exact ((smooth_continuousOn (joint_slab (PhaseSlab.joint_b (P := T.phase σ)) hθ)).mono hs).congr
    fun p hp => (T.phase_b hp.1).symm

/-- The length of `d` is its absolute value. -/
theorem defect_length (p : Event) :
    fieldLength T σ θ (defectField T σ θ) p = |((T.phase σ).jet p θ).d| := size_scalar _

/-- **The increments on a ray** in `st:fd152-4:row-continuity`. Here `X` and `Y` are the norms of
`χ` and `d` in `L²([0,r],dt)` on the ray, and `b ≤ 2` on `[0,r]`. The case `r = 0` is included. -/
theorem ray_increments (h : UniformDatum T Λ) (hγ : IsRay T σ θ c γ) (hr : r ≤ S)
    (hb : ∀ t ∈ Icc 0 r, T.b σ (t,γ t) θ ≤ 2) {t : ℝ} (ht : t ∈ Icc 0 r) :
    ENNReal.ofReal |tau (T.phase σ) (t,γ t) θ - tau (T.phase σ) (0,γ 0) θ| ≤
        (eLpNorm (fun s => fieldLength T σ θ (chiField T σ θ) (s,γ s)) 2
            (volume.restrict (Icc 0 r)) +
          eLpNorm (fun s => fieldLength T σ θ (defectField T σ θ) (s,γ s)) 2
            (volume.restrict (Icc 0 r))) ^ 2 ∧
      ENNReal.ofReal |T.b σ (t,γ t) θ - T.b σ (0,γ 0) θ| ≤
        2 * eLpNorm (fun s => fieldLength T σ θ (defectField T σ θ) (s,γ s)) 2
          (volume.restrict (Icc 0 r)) := by
  have hs : Icc 0 r ⊆ Icc 0 S := Icc_subset_Icc_right hr
  have ha := (ray_continuousOn hγ (joint_length (chi_joint T σ) θ)).mono hs
  have he := (ray_continuousOn hγ (joint_length (defect_joint T σ) θ)).mono hs
  obtain ⟨hτ,hβ,hd,hn⟩ := continuous_scalars T σ θ
  replace hτ := (ray_continuousOn hγ hτ).mono hs
  replace hβ := (ray_continuousOn hγ hβ).mono hs
  replace hd := (ray_continuousOn hγ hd).mono hs
  replace hn := (ray_continuousOn hγ hn).mono hs
  have hn₀ (s : ℝ) (hs' : s ∈ Icc 0 r) : 0 ≤ T.slab.n (s,γ s) ∧ T.slab.n (s,γ s) ≤ 1 :=
    ⟨by linarith [(h.lapse s (hs hs') (γ s)).1],(h.lapse s (hs hs') (γ s)).2⟩
  constructor
  · refine (increment_le ht (f := fun s => tau (T.phase σ) (s,γ s) θ)
      (g := fun s => |fieldLength T σ θ (chiField T σ θ) (s,γ s) +
        fieldLength T σ θ (defectField T σ θ) (s,γ s)| ^ 2)
      (fun s hs' => (trace_deriv hγ (hs hs')).mono hs)
      (hn.mul ((ha.pow 2).add (hd.mul hτ))).neg fun s hs' => ?_).trans ?_
    · have h₁ := trace_le (T := T) (σ := σ) (θ := θ) (p := (s,γ s)) (hs hs')
      have h₂ := defect_length (T := T) (σ := σ) (θ := θ) (s,γ s)
      have h₃ : 0 ≤ (T.phase σ).size (s,γ s) θ (chiField T σ θ (s,γ s)) :=
        AngularGeometry.PositivePhase.size_nonneg _ _
      change _ ≤ |(T.phase σ).size (s,γ s) θ (chiField T σ θ (s,γ s)) +
        fieldLength T σ θ (defectField T σ θ) (s,γ s)| ^ 2
      rw [h₂,sq_abs,abs_neg,abs_mul,abs_of_nonneg (hn₀ s hs').1]
      have h₄ : |(T.phase σ).size (s,γ s) θ (chiField T σ θ (s,γ s)) ^ 2 +
          ((T.phase σ).jet (s,γ s) θ).d * tau (T.phase σ) (s,γ s) θ| ≤
            (T.phase σ).size (s,γ s) θ (chiField T σ θ (s,γ s)) ^ 2 +
              |((T.phase σ).jet (s,γ s) θ).d| *
                (2 * (T.phase σ).size (s,γ s) θ (chiField T σ θ (s,γ s))) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg _),abs_mul]
        gcongr
      have h₅ := mul_le_of_le_one_left (abs_nonneg
        ((T.phase σ).size (s,γ s) θ (chiField T σ θ (s,γ s)) ^ 2 +
          ((T.phase σ).jet (s,γ s) θ).d * tau (T.phase σ) (s,γ s) θ)) (hn₀ s hs').2
      nlinarith [sq_nonneg |((T.phase σ).jet (s,γ s) θ).d|]
    · simp only [ENNReal.ofReal_pow (abs_nonneg _)]
      rw [← sq_norm (fun s => fieldLength T σ θ (chiField T σ θ) (s,γ s) +
        fieldLength T σ θ (defectField T σ θ) (s,γ s))]
      gcongr
      exact eLpNorm_add_le (ha.aestronglyMeasurable measurableSet_Icc)
        (he.aestronglyMeasurable measurableSet_Icc) one_le_two
  · refine (increment_le ht (f := fun s => T.b σ (s,γ s) θ)
      (g := fun s => 2 * |fieldLength T σ θ (defectField T σ θ) (s,γ s)|)
      (fun s hs' => (lapse_deriv hγ (hs hs')).mono hs)
      (hn.mul (hβ.mul hd)).neg fun s hs' => ?_).trans ?_
    · have h₂ := defect_length (T := T) (σ := σ) (θ := θ) (s,γ s)
      have h₃ := T.b_pos (σ := σ) (θ := θ) (p := (s,γ s)) (hs hs')
      rw [h₂,abs_abs,abs_neg,abs_mul,abs_mul,abs_of_nonneg (hn₀ s hs').1,abs_of_pos h₃]
      refine (mul_le_of_le_one_left (by positivity) (hn₀ s hs').2).trans ?_
      exact mul_le_mul_of_nonneg_right (hb s hs') (abs_nonneg _)
    · simp only [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      gcongr
      exact integral_le_norm (hr.trans T.le_one) he

end Curvature.Strategy.Provisional.RowContinuity
