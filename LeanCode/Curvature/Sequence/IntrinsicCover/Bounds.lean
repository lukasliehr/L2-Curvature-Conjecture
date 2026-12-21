import Curvature.Geometry.BallVolume
import Curvature.Sequence.ChartSobolev
import Curvature.Calculus.SeparatedCenters

/-!
# Uniform ball volumes, overlap and local estimates

For `st:a2-initial-jets:cover`, volume comparison at half the radius
gives the packing denominator. The ball of five times the radius
controls both the fourfold balls and the enlarged packing region.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Sequence.IntrinsicCover

open Harmonic (X volumeMeasure)
open CoverChart (δ lower upper scale ω₃ lower_pos upper_pos scale_pos omega_pos delta_lt delta_pos)

def c₀ : ℝ := lower * ω₃ / 4^3
def C₀ : ℝ := upper * ω₃ * 10^3

def S : ℝ := CoverChart.S
def N : ℝ := max 1 (max C₀ (C₀ / c₀))

theorem one_le_S : 1 ≤ S := CoverChart.one_le_S

theorem one_le_N : 1 ≤ N := le_max_left _ _

theorem c₀_pos : 0 < c₀ := div_pos (mul_pos lower_pos omega_pos) (by norm_num)

theorem C₀_pos : 0 < C₀ := mul_pos (mul_pos upper_pos omega_pos) (by norm_num)

private theorem cube {x : ℝ} (hx : 0 ≤ x) : (√x)^3 = x ^ (3/2:ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
  norm_num

universe u w z

local notation "I" => 𝓘(ℝ,X)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {r : ℝ}

theorem volumes {p : M} (c : CoverChart hg p r) :
    ENNReal.ofReal (c₀ * r^3) ≤ volumeMeasure hg (hg.spatialBall p (r/2)) ∧
    volumeMeasure hg (hg.spatialBall p (5*r)) ≤ ENNReal.ofReal (C₀ * r^3) := by
  have hr := c.radius.1
  let m := √(1-δ)
  have hm : 1/2 ≤ m := Real.le_sqrt_of_sq_le (by norm_num [δ])
  have hM : scale ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [δ]⟩
  have hmp : 0 < m := by linarith
  have hMp := scale_pos
  have hmM : m ≤ scale := Real.sqrt_le_sqrt (by linarith [delta_pos])
  have hl : m / 2 ≤ (r * m) / (r * scale) := by
    rw [mul_div_mul_left _ _ hr.ne']
    exact div_le_div_of_nonneg_left hmp.le hMp hM
  have hu : (r * scale) / (r * m) ≤ scale * 2 := by
    rw [mul_div_mul_left _ _ hr.ne']
    exact (div_le_div_of_nonneg_left hMp.le (by norm_num : (0:ℝ) < 1 / 2) hm).trans_eq (by ring)
  have hb (b : ℝ) (hp : 0 < b) (hb : b ≤ 5*r) :=
    hg.centered_ball_volume c.chart c.center c.origin (by norm_num : (0:ℝ) < 12)
      ((closedBall_subset_closedBall (by norm_num : (12:ℝ) ≤ 24)).trans c.target)
      (mul_pos hr hmp) (mul_le_mul_of_nonneg_left hmM hr.le)
      (fun _ hx => c.metric (ball_subset_ball (by norm_num : (12:ℝ) ≤ 24) hx)) hp
      (by nlinarith [mul_le_mul_of_nonneg_left hm hr.le])
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hb (r/2) (by positivity) (by linarith)).1
    have he : c₀ * r ^ 3 = (m/2) ^ 3 * (4*π/3) * (r/2)^3 := by
      rw [c₀, lower, ω₃, ← cube (sub_nonneg.mpr delta_lt.le)]
      unfold m
      ring
    rw [he]
    gcongr
  · refine (hb (5*r) (by positivity) le_rfl).2.1.trans (ENNReal.ofReal_le_ofReal ?_)
    have he : C₀ * r ^ 3 = (scale*2)^3 * (4*π/3) * (5*r)^3 := by
      rw [C₀, upper, ω₃, ← cube (add_nonneg zero_le_one delta_pos.le)]
      unfold scale
      ring
    rw [he]
    gcongr

theorem of_charts (hc : hg.LengthComplete) (hr : r ∈ Ioc (0:ℝ) 1)
    (h : ∀ p : M, Nonempty (CoverChart hg p r)) :
    ∃ Z : Set M, ControlledCover.{u,w,z,u} hg r S N (fun p : Z => p.val) := by
  let c (p : M) := Classical.choice (h p)
  have hv := fun p => volumes (c p)
  have hp := hr.1
  have hu (p : M) (b : ℝ) (hb : b ≤ 5*r) :
      volumeMeasure hg (hg.spatialBall p b) ≤ ENNReal.ofReal (C₀ * r^3) :=
    (measure_mono (show hg.spatialBall p b ⊆ hg.spatialBall p (5*r) from
      fun _ hx => lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hb))).trans (hv p).2
  obtain ⟨Z,hZ,_,hcover,hov⟩ := hg.separated_centers hp (by linarith : r ≤ 4*r)
    (mul_pos c₀_pos (pow_pos hp 3)) (mul_pos C₀_pos (pow_pos hp 3))
    (fun p => (hv p).1) (fun p => hu p _ (by linarith))
  refine ⟨Z, hc, hr, one_le_S, one_le_N, hZ, hcover, ?_, ?_, fun i => (c i.val).local_bounds⟩
  · intro x
    obtain ⟨hfin,hcard⟩ := hov x
    rw [mul_div_mul_right _ _ (pow_pos hp 3).ne'] at hcard
    exact ⟨hfin,hcard.trans (le_max_of_le_right (le_max_right _ _))⟩
  · intro i
    rw [IsRiemannian.spatialVolume_apply]
    exact (hu i.val _ (by linarith)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (by positivity)))

end Curvature.Sequence.IntrinsicCover
