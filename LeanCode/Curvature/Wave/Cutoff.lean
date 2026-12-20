import Curvature.Wave.Cutoff.Profile
import Curvature.Wave.System.Cone

/-!
# Cutoffs on shrinking balls

Proposition 18.8, `sc:wave:finite-propagation` (part04.tex, lines 524–567).
The derivative factor includes both the factor of two from the squared radius
and the scale. The support and limit lemmas use the sign of the radius,
since squaring the radius would otherwise produce a second cone.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Curvature.Wave

variable {d : ℕ} (n : ℕ) (R v : ℝ) (x₀ : Eucl d)

/-- Scaled difference of squared radii, denoted by `zₙ` in the proof. -/
def coneArgument (p : Point d) : ℝ :=
  n * ((R - v * p.1) ^ 2 - ‖p.2 - x₀‖ ^ 2)

def coneWeight (p : Point d) : ℝ := coneProfile (coneArgument n R v x₀ p)

def coneWeightFactor (p : Point d) : ℝ :=
  2 * n * coneProfileDeriv (coneArgument n R v x₀ p)

theorem coneWeight_nonneg (p : Point d) : 0 ≤ coneWeight n R v x₀ p :=
  coneProfile_nonneg _

theorem coneWeight_le_one (p : Point d) : coneWeight n R v x₀ p ≤ 1 :=
  coneProfile_le_one _

theorem coneWeightFactor_nonneg (p : Point d) : 0 ≤ coneWeightFactor n R v x₀ p :=
  mul_nonneg (by positivity) (coneProfileDeriv_nonneg _)

theorem continuous_coneArgument : Continuous (coneArgument n R v x₀) := by
  unfold coneArgument
  fun_prop

theorem continuous_coneWeight : Continuous (coneWeight n R v x₀) :=
  continuous_coneProfile.comp (continuous_coneArgument n R v x₀)

theorem continuous_coneWeightFactor : Continuous (coneWeightFactor n R v x₀) :=
  continuous_const.mul (continuous_coneProfileDeriv.comp (continuous_coneArgument n R v x₀))

theorem coneWeight_time (p : Point d) :
    HasDerivAt (fun s => coneWeight n R v x₀ (s, p.2))
      (-coneWeightFactor n R v x₀ p * (v * (R - v * p.1))) p.1 := by
  have hr : HasDerivAt (fun s => R - v * s) (-v) p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul v).const_sub R
  have hz := (((hr.fun_pow 2).sub_const (‖p.2 - x₀‖ ^ 2)).const_mul (n : ℝ))
  have hb := (coneProfile_hasDerivAt _).comp p.1 hz
  change HasDerivAt _ (coneProfileDeriv (coneArgument n R v x₀ p) * _) _ at hb
  unfold coneWeightFactor
  convert! hb using 1
  norm_num
  ring

theorem coneWeight_space (j : Fin d) (p : Point d) :
    HasDerivAt (fun s : ℝ => coneWeight n R v x₀ (p.1, p.2 + s • EuclideanSpace.single j 1))
      (-coneWeightFactor n R v x₀ p * (p.2 - x₀) j) 0 := by
  have hy : HasDerivAt (fun s : ℝ => p.2 + s • EuclideanSpace.single j 1 - x₀)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add p.2).sub_const x₀)
  have hy₂ : HasDerivAt (fun s : ℝ => ‖p.2 + s • EuclideanSpace.single j 1 - x₀‖ ^ 2)
      (2 * (p.2 - x₀) j) 0 := by
    simpa [EuclideanSpace.inner_single_right] using hy.norm_sq
  have hz := (hy₂.const_sub ((R - v * p.1) ^ 2)).const_mul (n : ℝ)
  have hb := (coneProfile_hasDerivAt _).comp 0 hz
  unfold coneWeightFactor
  convert! hb using 1
  simp only [coneArgument, zero_smul, add_zero]
  ring

variable {T : ℝ} {D : Set (Point d)}

theorem dt_coneWeight (hT : 0 < T) {p : Point d} (ht : p.1 ∈ Icc 0 T) :
    dt T (coneWeight n R v x₀) p = -coneWeightFactor n R v x₀ p * (v * (R - v * p.1)) :=
  (coneWeight_time n R v x₀ p).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT _ ht)

theorem dx_coneWeight (j : Fin d) (p : Point d) :
    dx (coneWeight n R v x₀) j p = -coneWeightFactor n R v x₀ p * (p.2 - x₀) j :=
  (coneWeight_space n R v x₀ j p).deriv

theorem regular_coneWeight (hT : 0 < T) (hD : D ⊆ slab T) :
    Regular T D (coneWeight n R v x₀) where
  cont := (continuous_coneWeight n R v x₀).continuousOn
  time p hp := by
    rw [dt_coneWeight n R v x₀ hT (hD hp)]
    exact (coneWeight_time n R v x₀ p).hasDerivWithinAt
  space j p _ := by
    rw [dx_coneWeight]
    exact coneWeight_space n R v x₀ j p
  dt_cont := by
    have hc : Continuous (fun p : Point d =>
        -coneWeightFactor n R v x₀ p * (v * (R - v * p.1))) :=
      (continuous_coneWeightFactor n R v x₀).neg.mul (by fun_prop)
    exact hc.continuousOn.congr fun p hp => dt_coneWeight n R v x₀ hT (hD hp)
  dx_cont j := by
    have hc : Continuous (fun p : Point d =>
        -coneWeightFactor n R v x₀ p * (p.2 - x₀) j) :=
      (continuous_coneWeightFactor n R v x₀).neg.mul
        ((EuclideanSpace.proj j).continuous.comp (continuous_snd.sub continuous_const))
    exact hc.continuousOn.congr fun p _ => dx_coneWeight n R v x₀ j p

variable {p : Point d}

theorem coneArgument_nonpos (hr : 0 ≤ R - v * p.1) (hout : R - v * p.1 ≤ ‖p.2 - x₀‖) :
    coneArgument n R v x₀ p ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr ((sq_le_sq₀ hr (norm_nonneg _)).mpr hout))

theorem coneWeight_eq_zero (hr : 0 ≤ R - v * p.1) (hout : R - v * p.1 ≤ ‖p.2 - x₀‖) :
    coneWeight n R v x₀ p = 0 :=
  if_pos (coneArgument_nonpos n R v x₀ hr hout)

theorem coneWeightFactor_eq_zero (hr : 0 ≤ R - v * p.1) (hout : R - v * p.1 ≤ ‖p.2 - x₀‖) :
    coneWeightFactor n R v x₀ p = 0 := by
  rw [coneWeightFactor, coneProfileDeriv, if_pos (coneArgument_nonpos n R v x₀ hr hout), mul_zero]

theorem dt_coneWeight_eq_zero (hT : 0 < T) (ht : p.1 ∈ Icc 0 T)
    (hr : 0 ≤ R - v * p.1) (hout : R - v * p.1 ≤ ‖p.2 - x₀‖) :
    dt T (coneWeight n R v x₀) p = 0 := by
  rw [dt_coneWeight n R v x₀ hT ht, coneWeightFactor_eq_zero n R v x₀ hr hout, neg_zero, zero_mul]

theorem dx_coneWeight_eq_zero (j : Fin d) (hr : 0 ≤ R - v * p.1)
    (hout : R - v * p.1 ≤ ‖p.2 - x₀‖) : dx (coneWeight n R v x₀) j p = 0 := by
  rw [dx_coneWeight, coneWeightFactor_eq_zero n R v x₀ hr hout, neg_zero, zero_mul]

theorem support_coneWeight (hr : ∀ t ∈ Icc 0 T, 0 ≤ R - v * t) :
    Function.support (coneWeight n R v x₀) ∩ slab T ⊆ cone T R v x₀ := by
  rintro p ⟨hp, ht⟩
  exact ⟨ht, lt_of_not_ge fun h => hp (coneWeight_eq_zero n R v x₀ (hr p.1 ht) h)⟩

/-- The relative support on a prefix lies in the closed cone. -/
theorem closure_support_coneWeight (hr : ∀ t ∈ Icc 0 T, 0 ≤ R - v * t) :
    closure (Function.support (coneWeight n R v x₀) ∩ slab T) ⊆ closedCone T R v x₀ :=
  closure_minimal ((support_coneWeight n R v x₀ hr).trans cone_subset_closedCone)
    (isClosed_closedCone T R v x₀)

theorem support_coneWeight_slice (t : ℝ) (hr : 0 ≤ R - v * t) :
    Function.support (fun x => coneWeight n R v x₀ (t, x)) ⊆ ball x₀ (R - v * t) := by
  intro x hx
  rw [mem_ball, dist_eq_norm]
  exact lt_of_not_ge fun h => hx (coneWeight_eq_zero n R v x₀ (p := (t, x)) hr h)

theorem tsupport_coneWeight_slice (t : ℝ) (hr : 0 ≤ R - v * t) :
    tsupport (fun x => coneWeight n R v x₀ (t, x)) ⊆ closedBall x₀ (R - v * t) :=
  closure_minimal ((support_coneWeight_slice n R v x₀ t hr).trans ball_subset_closedBall)
    isClosed_closedBall

theorem tendsto_coneWeight (t : ℝ) (x : Eucl d) (hr : 0 ≤ R - v * t) :
    Tendsto (fun n => coneWeight n R v x₀ (t, x)) atTop
      (𝓝 ((ball x₀ (R - v * t)).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ ball x₀ (R - v * t)
  · rw [indicator_of_mem hx]
    rw [mem_ball, dist_eq_norm] at hx
    have hpos := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hr).mpr hx)
    exact tendsto_coneProfile.comp ((tendsto_mul_const_atTop_of_pos hpos).mpr
      tendsto_natCast_atTop_atTop)
  · rw [indicator_of_notMem hx]
    rw [mem_ball, dist_eq_norm, not_lt] at hx
    simp only [coneWeight_eq_zero _ R v x₀ (p := (t, x)) hr hx]
    exact tendsto_const_nhds

end Curvature.Wave
