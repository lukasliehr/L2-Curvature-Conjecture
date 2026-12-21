import Curvature.Initial.FirstOrder.Estimate

/-!
# A single constant for all first-order graph estimates

For `st:fd067-1:graph-first-order`, use one finite real constant for
both alternatives on the incoming trace, the joint tensor bound and
the estimates of the metric derivative. The incoming inequality is
an extended-norm statement with no hypothesis on the bulk norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Ambient Label Φ)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open RicciCoordinates (grad)
open Sobolev (HasWeakDeriv axis)

def constant (n : ℕ) (C K : ℝ) : ℝ := (commonCost n C K).toReal

theorem ofReal_constant (n : ℕ) (C K : ℝ) :
    ENNReal.ofReal (constant n C K) = commonCost n C K :=
  ENNReal.ofReal_toReal (commonCost_finite n C K).ne

theorem constant_one (n : ℕ) (C K : ℝ) : 1 ≤ constant n C K := by
  rw [← ENNReal.one_le_ofReal,ofReal_constant]
  exact (by norm_num : (1:ℝ≥0∞) ≤ 3072).trans (incoming_cost n C K)

variable {ι : Type*} [Fintype ι]

structure Result (b : ℝ) (g : Field) (f : Label → ℝ) (T : ι → Ambient → ℝ)
    (u v : Ambient → ℝ) (ε D : ℝ) : Prop where
  positive : 1 ≤ D
  weak : ∀ i j, HasWeakDeriv volume (interiorSet b f) [axis j] (T i)
    (fun x => fderiv ℝ (T i) x (axis j))
  bound : energy b g f u v < ⊤ → ∃ z : ι → Trace b, Represents b f T z ∧
    total b g f T u z ≤ ENNReal.ofReal D * energy b g f u v
  incoming : eLpNorm u 2 (stripVolume b g f) ≤ ENNReal.ofReal D *
    (leaf g f u 2 (-2) + eLpNorm v 2 (stripVolume b g f))
  vanishing : (∀ i y, T i (Φ f (-2,y)) = 0) →
    eLpNorm v 2 (stripVolume b g f) < ⊤ →
    ∃ z : ι → Trace b, Represents b f T z ∧
      total b g f T u z + energy b g f u v ≤ ENNReal.ofReal D * eLpNorm v 2 (stripVolume b g f)
  metric : ∃ z : Metric.Path b, Metric.Represents g f z ∧
    eLpNorm (partialLength g) 4 volume + eLpNorm (partialLength g) 6 volume +
      Metric.traceSize g f z ≤ ENNReal.ofReal (D * ε)

theorem component_estimate {b C K ε : ℝ} {g : Field} {f dt : Label → ℝ}
    {T : ι → Ambient → ℝ} {u v : Ambient → ℝ}
    (h : GraphMeasures.Data b g f dt) (c : Components b g f T u v K)
    (hcomp : HasCompactSupport (grad g)) (hC : 1 ≤ C) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hsize : eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε)) :
    Result b g f T u v ε (constant (Fintype.card ι) C K) := by
  refine ⟨constant_one ..,weak c,fun he => ?_,?_,fun hz hd => ?_,?_⟩
  · obtain ⟨z,hz,ht⟩ := estimate h c hcomp hC hε hε' hsize he
    rw [ofReal_constant]
    exact ⟨z,hz,ht.trans (mul_le_mul_left (estimate_cost ..) _)⟩
  · rw [ofReal_constant]
    exact (incoming h c).trans (mul_le_mul_left (incoming_cost ..) _)
  · rw [ofReal_constant]
    exact vanishing h c hcomp hC hε hε' hsize hz hd
  · obtain ⟨z,hz,ht⟩ := Metric.estimate h hcomp hC hε hε' hsize
    rw [ENNReal.ofReal_mul (zero_le_one.trans (constant_one ..)),ofReal_constant]
    rw [ENNReal.ofReal_mul (Metric.metricCost_nonneg C)] at ht
    exact ⟨z,hz,ht.trans (mul_le_mul_left le_add_self _)⟩

end Curvature.Initial.FirstOrder
