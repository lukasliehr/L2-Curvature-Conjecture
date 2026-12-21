import Curvature.Weighted.Elliptic.Critical.Outer.Equation
import Curvature.Weighted.Elliptic.Critical.Outer.Integral
import Curvature.Weighted.Elliptic.Critical.Compact.Transfer

/-!
# Uniform bound on the Jacobi operator of the truncated solution

Step 3 of Theorem 16.25 (`sc:weighted-elliptic:scalar-critical`).
The right-hand side uses the original solution's energy and L⁶
norms. The coefficient uses just the ellipticity and the fixed
profile. In particular it is independent of the outer radius.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

open Harmonic (metricMatrix)
open Outer (firstCost secondCost derivativeCost ellipticity secondWeight)
local notation "I" => 𝓘(ℝ, X)

def outerCost (Λ : ℝ) :=
  ENNReal.ofReal (Λ ^ (3/4:ℝ)) +
  ENNReal.ofReal (derivativeCost Λ) * ENNReal.ofReal (Λ ^ (5/4:ℝ)) +
  (ENNReal.ofReal (ellipticity Λ) * secondCost + ENNReal.ofReal firstCost) *
    ENNReal.ofReal (Λ ^ (1/4:ℝ))

theorem outerCost_finite (Λ : ℝ) : outerCost Λ < ⊤ := by
  have he := Outer.secondCost_finite
  unfold outerCost
  finiteness

private theorem combine_outer (Λ : ℝ) (S D U : ℝ≥0∞) :
    ENNReal.ofReal (Λ ^ (3/4:ℝ)) * S +
      ENNReal.ofReal (derivativeCost Λ) * (ENNReal.ofReal (Λ ^ (5/4:ℝ)) * D) +
      (ENNReal.ofReal (ellipticity Λ) * secondCost + ENNReal.ofReal firstCost) *
        (ENNReal.ofReal (Λ ^ (1/4:ℝ)) * U) ≤ outerCost Λ * (S + D + U) := by
  conv_rhs => rw [outerCost,add_mul,add_mul]
  rw [← mul_assoc (ENNReal.ofReal (derivativeCost Λ)),
    ← mul_assoc (ENNReal.ofReal (ellipticity Λ) * secondCost + ENNReal.ofReal firstCost)]
  exact add_le_add (add_le_add (mul_le_mul_right (le_self_add.trans le_self_add) _)
    (mul_le_mul_right (le_add_self.trans le_self_add) _)) (mul_le_mul_right le_add_self _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (i : Fin A.ne) {V f : M → ℝ} {b : A.Energy} {R L : ℝ}

theorem outer_bound (hV : A.Potential V) (hR : A.R₀ ≤ R) (ha : 7*A.error V R ≤ 1/2)
    (hsol : A.EnergySolution V f b) (hL : 4*R < L) :
    let z := truncate (A.scalarPiece b.value (.inl i)) L
    eLpNorm (fun x => weight x * A.endJ i V z x) 2 (vol (exterior (2*R))) ≤
      outerCost A.Λ * (eLpNorm (fun p => A.w p * f p) 2 A.μ + ‖b‖ₑ + ‖b.value‖ₑ) := by
  let c := A.ends i
  let U := b.value ∘ c.symm
  let D := gradient (target c) U
  let G := metricMatrix c g
  let F := fun x => weight x * f (c.symm x)
  let Ω := exterior (2*R)
  let z := truncate (A.scalarPiece b.value (.inl i)) L
  let Y := fun x => weight x * A.endJ i V z x
  have hl : 1 ≤ L := by linarith [A.radius]
  have hs : (Ω : Set X) ⊆ c.target := A.outer_target i hR
  have hm := Measure.restrict_mono_set (volume : Measure X) hs
  have hu : AEStronglyMeasurable U (vol Ω) :=
    (chart_measurable hg (A.end_atlas i) (Lp.memLp b.value).1).mono_measure hm
  have hd : AEStronglyMeasurable D (vol Ω) :=
    (A.energy_local b (A.end_atlas i)).gradient_local.aestronglyMeasurable.mono_measure hm
  have hg' : AEStronglyMeasurable (drift G) (vol Ω) :=
    ((A.drift_continuous (.inl i)).mono hs).aestronglyMeasurable Ω.isOpen.measurableSet
  have hb : eLpNorm (drift G) 3 (vol Ω) ≤ 1 := by
    refine (A.filled_drift i V hR).trans (le_trans
      (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 7)) (ha.trans ?_))
    exact ENNReal.div_le_iff (by norm_num) (by simp) |>.mpr (by norm_num)
  obtain ⟨hf,hf'⟩ := A.weighted_V i f hsol.source hR
  have he : ∀ᵐ x ∂vol Ω, ‖Y x‖ ≤ ‖F x‖ + derivativeCost A.Λ * ‖D x‖ +
      (ellipticity A.Λ * (secondWeight L x * ‖U x‖) + firstCost * (‖drift G x‖ * ‖U x‖)) := by
    filter_upwards [A.outer_equation i hV hR hsol L,ae_restrict_mem Ω.isOpen.measurableSet] with x hx h'
    change A.endJ i V z x = _ at hx
    unfold Y
    rw [hx]
    exact Outer.pointwise G hl x (f (c.symm x)) (D x) (U x) (A.inverse_norm (.inl i) (hs h'))
  have hD := (eLpNorm_mono_measure D hm).trans (A.chart_gradient_bound b (.inl i))
  have hU := (eLpNorm_mono_measure U hm).trans (A.chart_value_bound b (.inl i))
  refine (Outer.integral_estimate A.one hl Measure.restrict_le_self hf hu hg' hd hb he).trans ?_
  exact (add_le_add (add_le_add hf' (mul_le_mul_right hD _))
    (mul_le_mul_right hU _)).trans (combine_outer ..)

end Curvature.Weighted.Elliptic.AtlasData
