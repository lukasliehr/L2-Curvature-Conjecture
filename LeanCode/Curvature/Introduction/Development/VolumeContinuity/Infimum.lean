import Curvature.Introduction.Development.CoreBalls

/-!
# Continuity of the infimum of all unit-scale volume ratios

For `st:fd208-1:volume-continuity`, the compact comparison and
the uniform exterior lower bound give the same multiplicative loss
for the two infima. No centre or radius realizing an infimum is needed.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.volumeRadius
open Harmonic (X volumeMeasure)

private def factor (α : ℝ) : ℝ := ((1-α)/(1+α))^3

private theorem factor_pos {α : ℝ} (ha : 0 < α) (ha' : α < 1 / 2) : 0 < factor α :=
  pow_pos (div_pos (by linarith) (by linarith)) _

private theorem factor_close {x y : ℝ} (h : x < y) :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧ x < factor α * y := by
  have hc : ContinuousAt (fun a => factor a * y) 0 := by
    unfold factor
    fun_prop (disch := norm_num)
  have he : ∀ᶠ a in 𝓝 (0:ℝ), x < factor a * y :=
    hc.eventually (lt_mem_nhds (by simpa [factor] using h))
  have ha : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < 1 / 2 ∧ x < factor a * y := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      mem_nhdsWithin_of_mem_nhds he] with a ha hb hy using ⟨ha,hb,hy⟩
  exact ha.exists

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
    {a b : BilinearField I M} {C : Set M} {α : ℝ}

private theorem compare_inf (ha : IsRiemannian I a) (hb : IsRiemannian I b)
    (hca : ha.LengthComplete) (hcb : hb.LengthComplete)
    (hα : 0 < α) (hα' : α < 1 / 2)
    (hcore : ∀ x ∈ C, ∀ r ∈ Ioc (0:ℝ) 1,
      (1-α)^3 * ballRatio hb x ((1-α)*r) ≤ ballRatio ha x r)
    (htail : ∀ x ∉ C, ∀ r ∈ Ioc (0:ℝ) 1, factor α * (4*π/3) ≤ ballRatio ha x r) :
    factor α * (volumeRadius hb 1).toReal ≤ (volumeRadius ha 1).toReal := by
  have hq := factor_pos hα hα'
  refine (real_le_iff ha hca (mul_nonneg hq.le ENNReal.toReal_nonneg)).mpr ?_
  intro x r hr
  by_cases hx : x ∈ C
  · have hs : (1-α)*r ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos (by linarith) hr.1,(mul_le_of_le_one_left hr.1.le (by linarith)).trans hr.2⟩
    have hu := (real_le_iff hb hcb ENNReal.toReal_nonneg).mp le_rfl x _ hs
    have hq' : factor α ≤ (1-α)^3 :=
      pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
        (div_le_self (by linarith) (by linarith)) _
    exact (mul_le_mul hq' hu ENNReal.toReal_nonneg (hq.le.trans hq')).trans (hcore x hx r hr)
  exact (mul_le_mul_of_nonneg_left (upper hb).2.2 hq.le).trans (htail x hx r hr)

variable {T : Type*} [TopologicalSpace T] {G : T → BilinearField I M}
    (hG : ∀ s, IsRiemannian I (G s)) (hc : ∀ s, (hG s).LengthComplete)
    (hj : JointlyContinuous G) (hv : ∀ t s, volumeMeasure (hG t) = volumeMeasure (hG s))
    (ht : ∀ s α, 0 < α → α < 1 / 2 →
      ∃ C : Set M, IsCompact C ∧ ∀ᶠ t in 𝓝 s, ∀ x ∉ C, ∀ r ∈ Ioc (0:ℝ) 1,
        ((1-α)/(1+α))^3 * (4*π/3) ≤ ballRatio (hG t) x r)

include hc hj hv ht

private theorem compare_near (s : T) (hα : 0 < α) (hα' : α < 1 / 2) :
    0 < (volumeRadius (hG s) 1).toReal ∧ ∀ᶠ t in 𝓝 s,
      factor α * (volumeRadius (hG s) 1).toReal ≤ (volumeRadius (hG t) 1).toReal ∧
      factor α * (volumeRadius (hG t) 1).toReal ≤ (volumeRadius (hG s) 1).toReal := by
  obtain ⟨C,hC,he⟩ := ht s α hα hα'
  obtain ⟨_,hb,c,hc',hl⟩ := core_balls hG hc hj s (fun t => hv t s) hC hα hα'
  have hu := he.self_of_nhds
  constructor
  · have hpos : 0 < min c (factor α * (4*π/3)) :=
      lt_min hc' (mul_pos (factor_pos hα hα') (by positivity))
    refine hpos.trans_le ((real_le_iff (hG s) (hc s) hpos.le).mpr ?_)
    intro x r hr
    by_cases hx : x ∈ C
    · exact (min_le_left _ _).trans (hl x hx r hr)
    · exact (min_le_right _ _).trans (hu x hx r hr)
  filter_upwards [hb,he] with t hb' he'
  exact ⟨compare_inf (hG t) (hG s) (hc t) (hc s) hα hα'
      (fun x hx r hr => (hb' x hx r hr).1) he',
    compare_inf (hG s) (hG t) (hc s) (hc t) hα hα'
      (fun x hx r hr => (hb' x hx r hr).2) hu⟩

theorem continuous_of_exterior :
    (∀ s, 0 < volumeRadius (hG s) 1 ∧ volumeRadius (hG s) 1 < ⊤) ∧
    Continuous (fun s => (volumeRadius (hG s) 1).toReal) := by
  constructor
  · intro s
    have hp := (compare_near hG hc hj hv ht s (by norm_num : (0:ℝ) < 1/4) (by norm_num)).1
    exact ⟨(ENNReal.toReal_pos_iff.mp hp).1,(upper (hG s)).2.1⟩
  refine continuous_iff_continuousAt.mpr fun s => tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨α,hα,hα',h⟩ := factor_close hb
    exact (compare_near hG hc hj hv ht s hα hα').2.mono fun _ hs => h.trans_le hs.1
  · intro b hb
    obtain ⟨α,hα,hα',h⟩ := factor_close hb
    exact (compare_near hG hc hj hv ht s hα hα').2.mono fun _ hs =>
      lt_of_mul_lt_mul_left (hs.2.trans_lt h) (factor_pos hα hα').le

end Curvature.volumeRadius
