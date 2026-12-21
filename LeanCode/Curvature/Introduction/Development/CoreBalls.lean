import Curvature.Introduction.Development.CoreBalls.Comparison
import Curvature.Introduction.Development.CoreBalls.Paths
import Curvature.Introduction.Development.CoreBalls.Ratio

/-!
# Ball comparisons for centres in a compact set

Lemma `st:fd208-1:core-balls`. The time parameter carries its own
topology. This includes relative neighbourhoods at the endpoints of
any interval. The fixed metric is the family at the selected time.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.volumeRadius
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {a b : BilinearField I M} {x : M} {c r : ℝ}

private theorem compare_ratio (ha : IsRiemannian I a) (hb : IsRiemannian I b)
    (h : ha.LengthComplete) (he : volumeMeasure hb = volumeMeasure ha)
    (hc : 0 < c) (hr : 0 < r)
    (hi : hb.spatialBall x (c*r) ⊆ ha.spatialBall x r) :
    c^3 * ballRatio hb x (c*r) ≤ ballRatio ha x r := by
  have hm := ENNReal.toReal_mono (finite_ball ha h x hr.le).ne (measure_mono hi)
  rw [ballRatio,ballRatio,he,mul_pow,← mul_div_assoc,mul_div_mul_left _ _ (pow_pos hc 3).ne']
  exact div_le_div_of_nonneg_right hm (pow_pos hr 3).le

variable {T : Type*} [TopologicalSpace T] {G : T → BilinearField I M}
    {C : Set M} {α : ℝ}

theorem core_balls (hG : ∀ s, IsRiemannian I (G s)) (hc : ∀ s, (hG s).LengthComplete)
    (hj : JointlyContinuous G) (s : T)
    (hv : ∀ t, volumeMeasure (hG t) = volumeMeasure (hG s))
    (hC : IsCompact C) (ha : 0 < α) (ha' : α < 1 / 2) :
    (∀ t x, ∀ r > (0:ℝ), volumeMeasure (hG t) ((hG t).spatialBall x r) < ⊤) ∧
    (∀ᶠ t in 𝓝 s, ∀ x ∈ C, ∀ r ∈ Ioc (0:ℝ) 1,
      (1-α)^3 * ballRatio (hG s) x ((1-α)*r) ≤ ballRatio (hG t) x r ∧
      (1-α)^3 * ballRatio (hG t) x ((1-α)*r) ≤ ballRatio (hG s) x r) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ C, ∀ r ∈ Ioc (0:ℝ) 1, b ≤ ballRatio (hG s) x r := by
  refine ⟨fun t x _ hr => finite_ball (hG t) (hc t) x hr.le,?_,
    compact_lower (hG s) (hc s) hC⟩
  obtain ⟨D,hD,hs⟩ := compact_buffer (hG s) (hc s) hC
  have hα : α < 1 := by linarith
  have hp := sub_pos.mpr hα
  filter_upwards [uniform_comparison hG hj s hD ha hα] with t ht
  intro x hx r hr
  have hl (y) (hy : y ∈ (hG s).spatialBall x 1) (v) := (ht y (hs x hx hy) v).1
  have hu (y) (hy : y ∈ (hG s).spatialBall x 1) (v) := (ht y (hs x hx hy) v).2
  have he (y) (_ : y ∈ (hG s).spatialBall x 1) (v) :
      (1-α)^2 * G s y v v ≤ G s y v v := by
    have hn : 0 ≤ G s y v v := by
      by_cases h : v = 0
      · simp [h]
      · exact ((hG s).positive y v h).le
    exact mul_le_of_le_one_left hn (by nlinarith)
  exact ⟨compare_ratio (hG t) (hG s) (hc t) (hv t).symm hp hr.1
    (short_ball_subset (hG t) (hG s) (hG s) hp hr.2 he hu),
    compare_ratio (hG s) (hG t) (hc s) (hv t) hp hr.1
      (short_ball_subset (hG s) (hG t) (hG s) hp hr.2 hl hl)⟩

end Curvature.volumeRadius
