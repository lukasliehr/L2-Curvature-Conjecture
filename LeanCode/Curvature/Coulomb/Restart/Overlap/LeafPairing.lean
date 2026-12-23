import Curvature.Coulomb.InitialFrame.Rotation
import Curvature.Coulomb.Restart.Intrinsic.Norms
import Curvature.Coulomb.Window.Linear

/-!
# Pairings with a divergence-free one-form

For Corollary `st:coulomb-restart:smooth-family:overlap`. Let `G` be a one-form of class `L²` on a
complete leaf with the cutoffs (E), and let `div_g G = 0` weakly. Then `∫ ⟨G,dv⟩ dμ = 0` for every
smooth `v` of class `L⁶` with `dv` in `L²`, since the tests are dense for these two norms. The
products of a matrix function with a one-form are bounded by the products of the lengths.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {i : ℕ} {g : BilinearField I X} (hg : IsRiemannian I g)

/-! ### Pointwise -/

/-- A bound of the values is a bound of the lengths. -/
theorem length_le_values {U : Field X V i} {U' : Field X W i} {x : X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖U' x v‖ ≤ c * ‖U x v‖) : length hg U' x ≤ c * length hg U x := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (length_nonneg hg _ _))
  have hb := Sequence.Bundle.frame_ortho hg x
  rw [mul_pow, Sequence.Bundle.length_sq hg hb, Sequence.Bundle.length_sq hg hb, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

theorem pair_sub_left (U U' G : Field X V i) (x : X) :
    pair hg (U - U') G x = pair hg U G x - pair hg U' G x := by
  have hb := Sequence.Bundle.frame_ortho hg x
  rw [pair, pair, pair, Sequence.Bundle.pair_sum hg hb, Sequence.Bundle.pair_sum hg hb,
    Sequence.Bundle.pair_sum hg hb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun J _ => inner_sub_left _ _ _

theorem pair_sub_right (U G G' : Field X V i) (x : X) :
    pair hg U (G - G') x = pair hg U G x - pair hg U G' x := by
  have hb := Sequence.Bundle.frame_ortho hg x
  rw [pair, pair, pair, Sequence.Bundle.pair_sum hg hb, Sequence.Bundle.pair_sum hg hb,
    Sequence.Bundle.pair_sum hg hb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun J _ => inner_sub_right _ _ _

/-- The product `x ↦ O(x)U(x)`. -/
def leftProduct (O : X → Mat₃) (U : Field X Mat₃ i) : Field X Mat₃ i := fun x =>
  (LinearMap.mulLeft ℝ (O x)).compMultilinearMap (U x)

/-- The product `x ↦ U(x)O(x)`. -/
def rightProduct (U : Field X Mat₃ i) (O : X → Mat₃) : Field X Mat₃ i := fun x =>
  (LinearMap.mulRight ℝ (O x)).compMultilinearMap (U x)

theorem leftProduct_apply (O : X → Mat₃) (U : Field X Mat₃ i) (x : X) (v : Fin i → X) :
    leftProduct O U x v = O x * U x v := rfl

theorem rightProduct_apply (O : X → Mat₃) (U : Field X Mat₃ i) (x : X) (v : Fin i → X) :
    rightProduct U O x v = U x v * O x := rfl

theorem length_leftProduct (O : X → Mat₃) (U : Field X Mat₃ i) (x : X) :
    length hg (leftProduct O U) x ≤ ‖O x‖ * length hg U x := by
  refine length_le_values hg (U := U) (U' := leftProduct O U) (norm_nonneg _) fun v => ?_
  rw [leftProduct_apply]
  exact Matrix.frobenius_norm_mul _ _

theorem length_rightProduct (O : X → Mat₃) (U : Field X Mat₃ i) (x : X) :
    length hg (rightProduct U O) x ≤ ‖O x‖ * length hg U x := by
  refine length_le_values hg (U := U) (U' := rightProduct U O) (norm_nonneg _) fun v => ?_
  rw [rightProduct_apply, mul_comm ‖O x‖]
  exact Matrix.frobenius_norm_mul _ _

theorem length_leftRotation {O : X → Mat₃} {x : X} (hO : (O x).transpose * O x = 1)
    (U : Field X Mat₃ i) : length hg (leftProduct O U) x ≤ length hg U x := by
  rw [← one_mul (length hg U x)]
  refine length_le_values hg (U := U) (U' := leftProduct O U) zero_le_one fun v => ?_
  rw [leftProduct_apply, one_mul, InitialFrame.norm_rotation_mul hO]

theorem length_rightRotation {O : X → Mat₃} {x : X} (hO : (O x).transpose * O x = 1)
    (U : Field X Mat₃ i) : length hg (rightProduct U O) x ≤ length hg U x := by
  rw [← one_mul (length hg U x)]
  refine length_le_values hg (U := U) (U' := rightProduct U O) zero_le_one fun v => ?_
  rw [rightProduct_apply, one_mul, InitialFrame.norm_mul_rotation hO]

/-! ### Integrals -/

/-- The pairing of two fields of class `L²`. -/
theorem pair_integral {U G : Field X V i} (hU : Mem hg 2 U) (hG : Mem hg 2 G) :
    Integrable (pair hg U G) (volumeMeasure hg) ∧
      |∫ x, pair hg U G x ∂volumeMeasure hg| ≤ size hg 2 U * size hg 2 G := by
  have hb (x : X) : ‖pair hg U G x‖ ≤ length hg U x * length hg G x :=
    Sequence.Bundle.pair_bound hg U G x
  have hi : Integrable (fun x => length hg U x * length hg G x) (volumeMeasure hg) :=
    hU.memLp.integrable_mul hG.memLp
  refine ⟨hi.mono' (pair_measurable hg hU.borel hG.borel) (.of_forall hb), ?_⟩
  refine (norm_integral_le_of_norm_le hi (.of_forall hb)).trans ?_
  have h := real_inner_le_norm (hU.memLp.toLp _) (hG.memLp.toLp _)
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp] at h
  refine (le_of_eq (integral_congr_ae ?_)).trans h
  filter_upwards [hU.memLp.coeFn_toLp, hG.memLp.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂]
  exact mul_comm _ _

theorem mem_sub {U G : Field X V i} {p : ℝ≥0∞} (hp : 1 ≤ p) (hU : Mem hg p U) (hG : Mem hg p G) :
    Mem hg p (U - G) where
  borel χ hχ J := (hU.borel χ hχ J).sub (hG.borel χ hχ J)
  finite := by
    refine (eLpNorm_mono_real fun x => ?_).trans_lt ((eLpNorm_add_le hU.memLp.1 hG.memLp.1
      hp).trans_lt (ENNReal.add_lt_top.mpr ⟨hU.finite, hG.finite⟩))
    rw [Real.norm_of_nonneg (length_nonneg hg _ x)]
    exact length_sub_le hg U G x

variable {hg}

/-- A weakly divergence-free one-form of class `L²` is orthogonal to `dv` for every smooth `v` of
class `L⁶` with `dv` in `L²`. -/
theorem pair_differential_zero {C : ℝ} (hs : IsSlice hg) (hE : IsExhausted hg C) {G : Field X V 1}
    (hG : Mem hg 2 G) (hd : ∀ w : Tests X V, divergence hg G w = 0) {v : X → V}
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (h₆ : eLpNorm v 6 (volumeMeasure hg) < ⊤)
    (h₂ : eLpNorm (length hg (differential v)) 2 (volumeMeasure hg) < ⊤) :
    ∫ x, pair hg G (differential v) x ∂volumeMeasure hg = 0 := by
  obtain ⟨φ, hφ⟩ := approximation_function hs (Or.inr ⟨rfl, C, hE⟩) hv h₆ h₂
  have hD : Mem hg 2 (differential v) :=
    Restart.mem_of_smooth (smooth_differential hg.toSmoothMetric hv) h₂
  have hT (n : ℕ) : Mem hg 2 (differential (φ n).val) := (test_mem hg (φ n)).differential
  have hl : Tendsto (fun n => size hg 2 G * size hg 2 (differential (φ n).val - differential v))
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => eLpNorm (length hg (differential (φ n).val - differential v)) 2
        (volumeMeasure hg)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => zero_le)
        fun _ => le_add_self
    have h₃ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁).const_mul (size hg 2 G)
    rwa [ENNReal.toReal_zero, mul_zero] at h₃
  refine abs_nonpos_iff.mp (ge_of_tendsto' hl fun n => ?_)
  have h₄ : ∫ x, pair hg G (differential (φ n).val) x ∂volumeMeasure hg = 0 :=
    neg_eq_zero.mp (hd (φ n))
  have h₅ : ∫ x, pair hg G (differential (φ n).val - differential v) x ∂volumeMeasure hg =
      -∫ x, pair hg G (differential v) x ∂volumeMeasure hg := by
    rw [integral_congr_ae (.of_forall fun x => pair_sub_right hg G _ _ x),
      integral_sub (pair_integral hg hG (hT n)).1 (pair_integral hg hG hD).1, h₄, zero_sub]
  rw [← abs_neg, ← h₅]
  exact (pair_integral hg hG (mem_sub hg one_le_two (hT n) hD)).2

end Curvature.Coulomb.Overlap
