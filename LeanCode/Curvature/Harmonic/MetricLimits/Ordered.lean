import Curvature.Harmonic.FixedChart
import Curvature.Harmonic.RicciFlatSmooth

/-!
# Comparing classical and weak limits on interior balls

For `st:fd019-2:metric-limits`, identify the weak arrays by uniqueness
before using the smooth representative in the two ordered H² norms.
-/

open Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart

open Extension.Ball.Density
open Sobolev.Ball (region Q Q_nonneg Q_le_sum)
open RicciCoordinates (Metric₂ Comparable OrderedJets WeakHarmonicRicciFlat)

variable {c : Point} {r ρ ε : ℝ} {g : ℕ → MetricField} {u : MetricField}
    {P : Point → Grad} {T : Point → Hess}

private theorem smooth_jets (hs : ContDiffOn ℝ ∞ u (ball c ρ))
    (hc : Comparable (region c ρ) (Real.exp ε) u)
    (hj : OrderedJets (region c ρ) u (fun x i => P x i) (fun x i j => T x i j)) :
    P =ᵐ[measure c ρ] D₁ u ∧ T =ᵐ[measure c ρ] D₂ u := by
  have hm : Metric₂ u (region c ρ) := by
    refine ⟨isOpen_ball, ?_, hc.symmetric, fun y hy => (hc.positive y hy).det_pos.ne'⟩
    exact hs.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  obtain ⟨hP,hT⟩ := hj.unique (hm.orderedJets (Ω := region c ρ))
  constructor
  · filter_upwards [hP] with x hx
    exact PiLp.ext (fun i => congrFun hx i)
  · filter_upwards [hT, ae_restrict_mem measurableSet_ball] with x hx hx'
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    exact (congrFun (congrFun hx i) j).trans
      (H_apply (hs.contDiffAt (isOpen_ball.mem_nhds hx')) (Sobolev.axis i) (Sobolev.axis j))

private theorem size_difference (hs : ContDiffOn ℝ ∞ u (ball c ρ))
    {v : MetricField} (hv : ContDiffOn ℝ ∞ v (ball c ρ))
    (hP : P =ᵐ[measure c ρ] D₁ u) (hT : T =ᵐ[measure c ρ] D₂ u) (hr : r < ρ) :
    orderedSize (region c r) 2 2 (v - u) (D₁ v - P) (D₂ v - T) =
      orderedSize (region c r) 2 2 (v - u) (D₁ (v - u)) (D₂ (v - u)) := by
  have hb : ∀ᵐ x ∂measure c r, (D₁ v - P) x = D₁ (v - u) x ∧
      (D₂ v - T) x = D₂ (v - u) x := by
    apply ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr.le)
    filter_upwards [hP,hT,ae_restrict_mem measurableSet_ball] with x hp ht hx
    have hu := hs.contDiffAt (isOpen_ball.mem_nhds hx)
    have hv' := hv.contDiffAt (isOpen_ball.mem_nhds hx)
    rw [Pi.sub_apply, Pi.sub_apply, D₁_sub hv' hu, D₂_sub hv' hu, hp, ht]
    exact ⟨rfl,rfl⟩
  have h₁ : D₁ v - P =ᵐ[measure c r] D₁ (v - u) := hb.mono fun _ h => h.1
  have h₂ : D₂ v - T =ᵐ[measure c r] D₂ (v - u) := hb.mono fun _ h => h.2
  simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl]
  exact congrArg₂ (· + ·) (congrArg (_ + ·) (eLpNorm_congr_ae h₁)) (eLpNorm_congr_ae h₂)

/-- Both statements concern classical derivatives of the actual
difference of the fields. All arrays have finite norms. -/
theorem Converges.classical (h : Converges c ρ g u) (s : Sequence c ρ ε g)
    (hw : WeakHarmonicRicciFlat (region c ρ) (Real.exp ε) u)
    (hr : 0 < r) (hrρ : r < ρ) :
    let v := fun n => g n - u
    (∀ n, OrderedData (region c r) 2 2 (v n) (D₁ (v n)) (D₂ (v n))) ∧
    Tendsto (fun n => orderedSize (region c r) 2 2 (v n) (D₁ (v n)) (D₂ (v n))) atTop (𝓝 0) ∧
    Tendsto (fun n => Q (region c r) 2 (v n) (D₁ (v n)) (D₂ (v n))) atTop (𝓝 0) := by
  intro v
  obtain ⟨P,T,hj,hl⟩ := h
  have hs : ContDiffOn ℝ ∞ u (ball c ρ) := hw.smooth.1
  obtain ⟨hP,hT⟩ := smooth_jets hs hw.1 hj
  have hd (n) := ordered_of_smooth ((s.smooth n).sub hs) hrρ
  have ht : Tendsto (fun n => orderedSize (region c r) 2 2 (v n) (D₁ (v n)) (D₂ (v n)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hl r hr hrρ).2.2
      (fun _ => zero_le) fun n => ?_
    rw [size_difference hs (s.smooth n) hP hT hrρ]
    exact le_add_left le_rfl
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hreal
  exact ⟨hd,ht,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
    (fun n => Q_nonneg _ _ _ _ _) (fun n => Q_le_sum (hd n))⟩

end Curvature.Harmonic.FixedChart
