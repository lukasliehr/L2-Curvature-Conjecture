import Curvature.Harmonic.Blowup
import Curvature.Harmonic.Compactness
import Curvature.Harmonic.FlatImprovement
import Curvature.Harmonic.PositiveRadius

/-!
# The normalized harmonic radius bound

`sc:harmonic:radius-theorem`, Steps 1–3. Each selected index carries
its own manifold, topology, Borel structure and rescaled metric. In
particular, the two extractions in the compactness theorem reindex the
same underlying metrics used in the point selection.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Harmonic.RadiusTheorem

open LimitNotation
local notation "I" => 𝓘(ℝ, X)

/-- The counterexample at level n, after point selection. -/
structure Packet (v ε : ℝ) (n : ℕ) where
  M : Type
  [topology : TopologicalSpace M]
  [charts : ChartedSpace X M]
  [smooth : IsManifold I ∞ M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  [connected : ConnectedSpace M]
  [measurable : MeasurableSpace M]
  [borel : BorelSpace M]
  g : BilinearField I M
  metric : IsRiemannian I g
  point : M
  L : ℝ
  length : ((n:ℝ)+1)/2 ≤ L
  center : radius metric ε point = 1
  lower : ∀ y ∈ metric.spatialBall point L, ENNReal.ofReal (1/2) ≤ radius metric ε y
  ricci : ricciSize metric (metric.spatialBall point L) ≤ ENNReal.ofReal (√(1/((n:ℝ)+1)))
  compact : ∀ r, 0 < r → r ≤ L → IsCompact (closedBall metric point r)
  growth : ∀ r, 0 < r → r ≤ L →
    ENNReal.ofReal (v * r^3) ≤ volumeMeasure metric (metric.spatialBall point r)

attribute [local instance] Packet.topology Packet.charts Packet.smooth Packet.hausdorff
  Packet.countable Packet.connected Packet.measurable Packet.borel

variable {v ε : ℝ}

/-- If the normalized test fails, the selected radius is strictly
positive, even when the scaled radius supremum need not be attained. -/
theorem packet (hv : 0 < v) (he : ε ∈ Ioc (0:ℝ) ε₁) (n : ℕ)
    (h : ¬ Normalized.{0} v ε (1 / ((n:ℝ)+1))) : Nonempty (Packet v ε n) := by
  have he' : ε ∈ Ioo (0:ℝ) (1/10) := ⟨he.1,by linarith [he.2,ε₁_le]⟩
  have hd : 0 < 1 / ((n:ℝ)+1) := by positivity
  by_contra hn
  apply h
  refine ⟨he',hv,hd,?_⟩
  intro M _ _ _ _ _ _ _ _ g hg p hk hR hV
  by_contra! hlow
  have h₁ : radius hg ε p < 1 := hlow.trans_le (by
    exact (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))).trans_eq (by simp))
  have hfin := h₁.trans (by simp : (1:ℝ≥0∞) < ⊤)
  have hc : (radius hg ε p).toReal < 1 / ((n:ℝ)+1) := by
    rwa [← ENNReal.ofReal_lt_ofReal_iff hd,ENNReal.ofReal_toReal hfin.ne]
  obtain ⟨x,s,L,hs,_,hsp,hL,hL₀,heq,hr,hP,hb⟩ := blowup_sequence hg he' hv hk hR hV h₁
    (fun y _ => positive_radius hg he' y)
  have hpos := hs.trans_le hsp
  have hL' : ((n:ℝ)+1)/2 ≤ L := by
    apply le_trans _ hL
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hc
    linarith
  exact hn ⟨{
    M := M
    g := (s^2)⁻¹ • g
    metric := rescaled_metric hg hs
    point := x
    L := L
    length := hL'
    center := heq
    lower := hr
    ricci := hP.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hsp.trans hc.le)))
    compact := fun r hr h => (hb r hr h).1
    growth := fun r hr h => (hb r hr h).2 }⟩

theorem impossible (hv : 0 < v) (he : ε ∈ Ioc (0:ℝ) ε₁)
    (P : ∀ n : ℕ, Packet v ε n) : False := by
  let L := fun n => (P n).L
  have hL (n) : 0 < L n := lt_of_lt_of_le (by positivity) (P n).length
  have ht : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*b))]
      with n hn
    exact le_trans (by linarith) (P n).length
  have hr : Tendsto (fun n => ricciSize (P n).metric
      ((P n).metric.spatialBall (P n).point (L n))) atTop (𝓝 0) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
    rw [Real.sqrt_zero, ENNReal.ofReal_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => zero_le) fun n => (P n).ricci
  have hvol (k : ℕ) (hk : 0 < k) := (ht.eventually (eventually_ge_atTop (k:ℝ))).mono
    (fun n hn => (P n).growth k (by positivity) hn)
  obtain ⟨i,hi,B,hB,⟨D⟩⟩ := compactness_theorem (M := fun n => (P n).M)
    (g := fun n => (P n).g) (fun n => (P n).metric) (fun n => (P n).point) he
    (by norm_num : (0:ℝ) < 1/2) hv hL ht (fun n => (P n).compact)
    (fun n => (P n).lower) hr hvol
  obtain ⟨j,_,hj⟩ := D.flat_improvement.exists
  change 2 < radius (P (i j)).metric ε (P (i j)).point at hj
  rw [(P (i j)).center] at hj
  norm_num at hj

theorem exists_normalized (hv : 0 < v) (he : ε ∈ Ioc (0:ℝ) ε₁) :
    ∃ n : ℕ, Normalized.{0} v ε (1 / ((n:ℝ)+1)) := by
  by_contra! h
  exact impossible hv he fun n => Classical.choice (packet hv he n (h n))

end Curvature.Harmonic.RadiusTheorem
