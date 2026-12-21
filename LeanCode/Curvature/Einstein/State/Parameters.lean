import Curvature.Einstein.State.Distance
import Curvature.Einstein.State.Stationary

/-!
# Choosing the common time before the data

Lemma 27.36. Only the order-two estimate and the difference estimate
enter the choice of time. Higher-order estimates use this very time.

See `st:fd029-3:iteration-bounds`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State decode)

variable {Λ I₂ : ℝ}

structure Parameters (hΛ : 1 ≤ Λ) (I₂ : ℝ) where
  T : ℝ
  H : ℝ
  a : ℕ → ℝ
  b : ℝ
  positive : 0 < T
  cap : T ≤ 1
  nonnegative : 0 ≤ I₂
  low : H = 2 * initialFactor (Filled.outer hΛ) * I₂ + 1
  bound : 1 ≤ H
  energy : ∀ r, 2 ≤ r → EnergyEstimate (canonical hΛ) (Filled.outer hΛ) r H (a r)
  rate : ∀ r, 1 ≤ a r
  difference : DistanceEstimate (Filled.outer hΛ) H b
  range_time : T * velocityBound * H ≤ Filled.delta Λ / 2
  energy_time : T * a 2 ≤ 1/8
  contraction_time : T * b ≤ 1/4

theorem parameters (hΛ : 1 ≤ Λ) (hI : 0 ≤ I₂) : Nonempty (Parameters hΛ I₂) := by
  let L := Filled.outer hΛ
  let H := 2 * initialFactor L * I₂ + 1
  have hd := one_le_initialFactor L
  have hH : 1 ≤ H := by unfold H; nlinarith
  obtain ⟨b,hb,hb'⟩ := distance_estimate L hH
  choose a ha he using fun r : ℕ =>
    normalized_energy (canonical hΛ) L (max 2 r) (le_max_left _ _) H hH
  have he' (r : ℕ) (hr : 2 ≤ r) : EnergyEstimate (canonical hΛ) L r H (a r) := by
    have hu : EnergyEstimate (canonical hΛ) L (max 2 r) H (a r) := he r
    rwa [max_eq_right hr] at hu
  let c := Filled.delta Λ / 2 / (velocityBound * H)
  let d := (1/8:ℝ) / a 2
  let e := (1/4:ℝ) / b
  let T := min (min 1 c) (min d e)
  have hc := Filled.delta_pos hΛ
  have hv := velocityBound_pos
  have h₂ := ha 2
  have ht : 0 < T := by unfold T c d e; positivity
  have h₁ : T ≤ min 1 c := min_le_left _ _
  have h₃ : T ≤ min d e := min_le_right _ _
  refine ⟨T,H,a,b,ht,h₁.trans (min_le_left _ _),hI,rfl,hH,he',ha,hb',?_,?_,?_⟩
  · rw [mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < velocityBound * H)).mp (h₁.trans (min_le_right _ _))
  · exact (le_div_iff₀ (zero_lt_one.trans_le h₂)).mp (h₃.trans (min_le_left _ _))
  · exact (le_div_iff₀ (zero_lt_one.trans_le hb)).mp (h₃.trans (min_le_right _ _))

namespace Parameters
variable {hΛ : 1 ≤ Λ} (p : Parameters hΛ I₂)

def high (r : ℕ) := initialFactor (Filled.outer hΛ) * Real.exp (2 * p.a r * p.T)

theorem one_le_high (r : ℕ) : 1 ≤ p.high r := by
  have ha := zero_lt_one.trans_le (p.rate r)
  have ht := p.positive
  exact one_le_mul_of_one_le_of_one_le (one_le_initialFactor _)
    (Real.one_le_exp_iff.mpr (by positivity))

theorem zero_mem : (0:ℝ) ∈ Icc (-p.T) p.T := ⟨neg_nonpos.mpr p.positive.le,p.positive.le⟩

theorem nonempty : (Icc (-p.T) p.T).Nonempty := ⟨0,p.zero_mem⟩

end Parameters
end Curvature.Einstein.Iteration
