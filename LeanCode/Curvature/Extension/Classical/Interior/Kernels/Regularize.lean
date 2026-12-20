import Curvature.Extension.Classical.Interior.Kernels.Bounds
import Curvature.Extension.Radial.RightInverse.Translate

/-!
# Smooth regularization at the separation scale

Cut a homogeneous kernel off once, strictly inside a fixed distance.
Dilation gives exact powers of the separation parameter at every
derivative order. On the region used for the convolution tests the
new kernel is the original one.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior.Kernels

open Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : X → F} {c b : ℝ} {q : ℕ}

def removed (c : ℝ) (K : X → F) (z : X) :=
  Weighted.outward (c / 4) (c / 2) 0 z • K z

theorem removed_eq (hc : 0 < c) (K : X → F) {z : X} (hz : c / 2 ≤ ‖z‖) :
    removed c K z = K z := by
  rw [removed, Weighted.outward_one (by positivity : 0 ≤ c / 4)
    (by linarith : c / 4 < c / 2) (by simpa using hz), one_smul]

theorem removed_smooth (hc : 0 < c) (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z) :
    ContDiff ℝ ∞ (removed c K) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : X) (show 0 < c / 4 by positivity)] with y hy
    rw [removed, Weighted.outward_zero (by positivity : 0 ≤ c / 4)
      (by linarith : c / 4 < c / 2) (by simpa using (mem_ball_zero_iff.mp hy).le), zero_smul]
  exact (Weighted.outward_smooth _ _ _).contDiffAt.smul (hK z hz)

theorem removed_bound (hc : 0 < c) (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hh : Radial.Homogeneous (-(q : ℤ)) K) : BoundedJets (removed c K) univ := by
  have hs := removed_smooth hc hK
  choose A hA ha using hh.derivative_bound hK
  choose B hB using fun n => (isCompact_closedBall (0 : X) (c / 2)).exists_bound_of_continuousOn
    (hs.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).continuousOn
  refine ⟨fun n => max (B n) (A n * (c/2) ^ (-(q : ℤ) - n)), fun n z _ => ?_⟩
  rcases le_or_gt ‖z‖ (c/2) with hz | hz
  · exact (hB n z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left _ _)
  have he : removed c K =ᶠ[𝓝 z] K :=
    ((isOpen_lt continuous_const continuous_norm).eventually_mem hz).mono
      fun _ h => removed_eq hc K (le_of_lt h)
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  refine (ha n z (norm_pos_iff.mp (by linarith))).trans (le_max_of_le_right ?_)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hA n))
  rw [← Real.rpow_intCast, ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hz.le (by push_cast; linarith)

def regular (q : ℕ) (c b : ℝ) (K : X → F) (z : X) : F :=
  (b ^ q)⁻¹ • removed c K (b⁻¹ • z)

theorem regular_eq (hc : 0 < c) (hb : 0 < b) (hh : Radial.Homogeneous (-(q : ℤ)) K)
    {z : X} (hz : c*b/2 ≤ ‖z‖) : regular q c b K z = K z := by
  have hn : c/2 ≤ ‖b⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hb]
    linarith
  rw [regular, removed_eq hc K hn, hh _ (inv_pos.mpr hb) _
    (norm_pos_iff.mp ((show 0 < c*b/2 by positivity).trans_le hz)),
    zpow_neg, zpow_natCast, inv_pow, inv_inv, inv_smul_smul₀ (pow_ne_zero _ hb.ne')]

theorem regular_smooth (hc : 0 < c) (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z) (q : ℕ) (b : ℝ) :
    ContDiff ℝ ∞ (regular q c b K) :=
  contDiff_const.smul ((removed_smooth hc hK).comp (by fun_prop))

/-- Uniform in the positive scale, including scales tending to zero. -/
theorem regular_uniform (hc : 0 < c) (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hh : Radial.Homogeneous (-(q : ℤ)) K) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ (n : ℕ) (b : ℝ), 0 < b → ∀ z,
      ‖iteratedFDeriv ℝ n (regular q c b K) z‖ ≤ C n * (b ^ (q + n))⁻¹ := by
  obtain ⟨A, hA⟩ := removed_bound hc hK hh
  refine ⟨A, fun n => (norm_nonneg _).trans (hA n 0 (mem_univ _)), fun n b hb z => ?_⟩
  have hs : ContDiff ℝ ∞ (fun z => removed c K (b⁻¹ • z)) :=
    (removed_smooth hc hK).comp (by fun_prop)
  unfold regular
  rw [iteratedFDeriv_const_smul_apply'
    ((hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffAt (x := z)),
    Radial.iterated_dilation _ (inv_pos.mpr hb), norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_add,
    mul_inv, inv_pow]
  calc
    _ ≤ (b ^ q)⁻¹ * ((b ^ n)⁻¹ * A n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA n (b⁻¹ • z) (mem_univ _))
        (by positivity)) (by positivity)
    _ = _ := by ac_rfl

end Curvature.Extension.Classical.Interior.Kernels
