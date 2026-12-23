import Curvature.Strategy.NormalGraph.MetricConnection
import Curvature.Strategy.NormalGraph.TransportSources

/-!
# Metric derivatives and the lapse in normal labels

Lemma `st:fm039-2:graph-transport`. The slice bounds of the sources control the rate of the
Cartesian Christoffel symbols in `L²(dx)`, and integration over `[0,S]` with `S ≤ 1` controls the
Cartesian derivatives of the metric. The bound for the differential of the lapse is one on the
leaves themselves, since the labels are isometric.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open NormalLapse.Product (G n)
open Optical.Lapse.Labels (framed)
open Tensor (ofFormField covariantDerivative)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

/-- The constant `C₆(Q) = C_Sob Q^{3/2}`. -/
def sixConstant (Q : ℝ) : ℝ := Sobolev.S₃ * Q ^ (3/2:ℝ)

/-- The constant `C_k(Q) = 2 + (2√2+1) C_Sob^{3/2} Q^{9/4}`. -/
def secondConstant (Q : ℝ) : ℝ := 2 + (2 * √2 + 1) * Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ)

/-- The constant `C(Q) = 3Q² + 6Q^{13/4}(C_k(Q) + C₆(Q)^{3/2})`. -/
def transportConstant (Q : ℝ) : ℝ :=
  3 * Q ^ 2 + 6 * Q ^ (13/4:ℝ) * (secondConstant Q + sixConstant Q ^ (3/2:ℝ))

section Constants

variable {Q : ℝ} (hQ : 1 ≤ Q)
include hQ

theorem one_le_six : 1 ≤ sixConstant Q := ReferenceLapse.one_le_sobolev hQ

theorem six_power : sixConstant Q ^ (3/2:ℝ) = Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) := by
  have hq : (0:ℝ) ≤ Q := zero_le_one.trans hQ
  rw [sixConstant,Real.mul_rpow Sobolev.S₃_pos.le (Real.rpow_nonneg hq _),← Real.rpow_mul hq]
  norm_num

theorem second_eq_six : secondConstant Q = 2 + (2 * √2 + 1) * sixConstant Q ^ (3/2:ℝ) := by
  rw [six_power hQ,secondConstant,mul_assoc]

theorem second_pos : 0 < secondConstant Q := by
  rw [second_eq_six hQ]
  have := Real.rpow_nonneg (zero_le_one.trans (one_le_six hQ)) (3/2:ℝ)
  positivity

theorem transport_pos : 0 < transportConstant Q := by
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have h₁ := second_pos hQ
  have h₂ := Real.rpow_nonneg (zero_le_one.trans (one_le_six hQ)) (3/2:ℝ)
  unfold transportConstant
  positivity

end Constants

universe u
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)

/-- **Lemma** `st:fm039-2:graph-transport`. The slab `S` lies over `[0,τ]` with an adapted frame and
`P` is a normal product with labels in `ℝ³`. The first supremum is over the leaves with their own
metrics and volumes, the second one is the Euclidean length in Lebesgue measure. An infinite
initial size is allowed. -/
theorem graph_transport {Q m : ℝ} (hS : S.τ ≤ 1) (hQ : 1 ≤ Q)
    (hc : ∀ s : S.J, Comparable (G A₄ S.g F s) Q) (hn : ∀ (s : S.J) x, n A₄ S.g S.t F s x ≤ 1)
    (hm : m ≤ 1) (hb : (framed P S.setting).ConnectionBounds m) :
    (⨆ s : S.J, eLpNorm ((S.riemannian s).differentialNorm fun z : S.Leaf s => S.n z.val) 3
      (S.μ s)) ≤ ENNReal.ofReal (sixConstant Q ^ (1/2:ℝ) * m) ∧
    (⨆ t ∈ Icc 0 S.τ,
        eLpNorm (fun x => formArray (metricGradient (G A₄ S.g F t) x)) 2 volume) ≤
      ENNReal.ofReal (transportConstant Q) *
        (eLpNorm (fun x => formArray (metricGradient (G A₄ S.g F 0) x)) 2 volume +
          ENNReal.ofReal m) := by
  have hm₀ : 0 ≤ m := hb.nonneg
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have hD₀ : 0 ≤ sixConstant Q := zero_le_one.trans (one_le_six hQ)
  have hK := second_pos hQ
  have hp := Real.rpow_nonneg hD₀ (3/2:ℝ)
  have key := transport_sources S P Harmonic.ExteriorChart.basis hQ hc hn hm hb
  refine ⟨iSup_le fun s => (lapse_norm_leaf S P 3 s).trans_le (key s).2.2.2,
    iSup₂_le fun t ht => ?_⟩
  let B := 3 * Q ^ (9/4:ℝ) * (secondConstant Q + sixConstant Q ^ (3/2:ℝ)) * m
  have hB : 0 ≤ B := by positivity
  have hv (r : ℝ) (hr : r ∈ Icc 0 S.τ) :
      eLpNorm (fun x => connArray (gammaRate S.τ (G A₄ S.g F) r x)) 2 volume ≤
        ENNReal.ofReal B := by
    refine (connection_speed S.positive hQ (metric_path S P hc) (lapse_path S P) (second_path S P)
      (fun u hu x => ⟨S.n_pos _,hn ⟨u,hu⟩ x⟩) (fun u hu x v w => P.metric_evolution hu x v w)
      hr).trans ?_
    obtain ⟨-,h₁,h₆,h₃⟩ := key ⟨r,hr⟩
    refine (mul_le_mul_right (add_le_add h₁ (mul_le_mul' h₃ h₆)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₂ : m ^ 2 ≤ m := by nlinarith only [hm₀,hm]
    have h₄ : sixConstant Q ^ (1/2:ℝ) * m * (sixConstant Q * m) =
        sixConstant Q ^ (3/2:ℝ) * m ^ 2 := by
      rw [show (3/2:ℝ) = 1/2 + 1 by norm_num,Real.rpow_add_one
        (zero_lt_one.trans_le (one_le_six hQ)).ne']
      ring
    change 3 * Q ^ (9/4:ℝ) * ((2 + (2 * √2 + 1) * sixConstant Q ^ (3/2:ℝ)) * m +
      sixConstant Q ^ (1/2:ℝ) * m * (sixConstant Q * m)) ≤ B
    rw [h₄,← second_eq_six hQ]
    have h₅ := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left h₂ hp)
      (secondConstant Q * m)) (by positivity : 0 ≤ 3 * Q ^ (9/4:ℝ))
    refine h₅.trans_eq ?_
    change _ = 3 * Q ^ (9/4:ℝ) * (secondConstant Q + sixConstant Q ^ (3/2:ℝ)) * m
    ring
  refine (metric_from_connection S.positive hQ (metric_path S P hc) hB hv ht).trans ?_
  have h₁ : 2 * Q * B * t ≤ transportConstant Q * m := by
    have h₂ : 2 * Q * B = 6 * Q ^ (13/4:ℝ) * (secondConstant Q + sixConstant Q ^ (3/2:ℝ)) * m := by
      rw [show (13/4:ℝ) = 9/4 + 1 by norm_num,Real.rpow_add_one hq.ne']
      ring
    refine (mul_le_of_le_one_right (by positivity) (ht.2.trans hS)).trans ?_
    rw [h₂]
    refine mul_le_mul_of_nonneg_right ?_ hm₀
    exact le_add_of_nonneg_left (by positivity)
  have h₂ : 3 * Q ^ 2 ≤ transportConstant Q := le_add_of_nonneg_right (by positivity)
  rw [mul_add,← ENNReal.ofReal_mul (transport_pos hQ).le]
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _) (ENNReal.ofReal_le_ofReal h₁)

end Curvature.Strategy.NormalGraph
