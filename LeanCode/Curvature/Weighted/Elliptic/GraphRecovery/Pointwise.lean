import Curvature.Weighted.Elliptic.GraphRecovery.Product

/-!
# Pointwise control of the localized equation

Bound the two mixed products in the ordered array separately. The
drift is estimated only on the support of the given chart member.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix)
open Harmonic.MetricChange (jac changed)
open Extension.Ball.Density (D₁)
open RicciCoordinates (Mat)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Extension.Ball.Density (D₂)
open Green (covectorLength)
open Sobolev (axis)
open Mixed (unitIndex)

open Extension.Ball.Density (block block_le)

namespace GraphRecovery

theorem product_bound (a : Mat 3) (z d : X) (H : Sobolev.Gradient 3 X)
    (u : ℝ) {K D : ℝ} (ha : ‖a‖ ≤ K) (hz : ‖z‖ ≤ D) :
    |∑ i, ∑ j, a i j * (z j * d i + z i * d j + H j i * u)| ≤
      K * (3 * (2 * D * ‖d‖ + ‖H‖ * ‖u‖)) := by
  let B (i j : Fin 3) := z j * d i + z i * d j + H j i * u
  have hp := (norm_nonneg _).trans hz
  have hk := (norm_nonneg _).trans ha
  have h (i j : Fin 3) : ‖z j * d i‖ ≤ D * ‖d‖ := by
    rw [norm_mul]
    exact mul_le_mul ((PiLp.norm_apply_le _ _).trans hz) (PiLp.norm_apply_le _ _) (norm_nonneg _) hp
  have he (i j : Fin 3) : ‖B i j‖ ≤ 2 * D * ‖d‖ + ‖H‖ * ‖u‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [mul_assoc,two_mul]; exact add_le_add (h i j) (h j i)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((PiLp.norm_apply_le (H j) i).trans (PiLp.norm_apply_le H j)) (norm_nonneg _)
  have hc : ‖block B‖ ≤ 3 * (2 * D * ‖d‖ + ‖H‖ * ‖u‖) := by
    simpa only [Nat.cast_ofNat] using! block_le (by positivity) B he
  exact (scalar_contraction a (block B)).trans (mul_le_mul ha hc (norm_nonneg _) hk)

end GraphRecovery

namespace CoreAtlas
variable (A : CoreAtlas M) (q : A.Index) (Λ : ℝ) (B : ℝ≥0∞)

def slopeCost := (√3 * Λ) * (3/2 * Λ * A.nearCost q Λ B + 6 * A.ηGrad q)

end CoreAtlas

namespace AtlasData
variable (A : AtlasData hg) (q : A.Index) {u V : M → ℝ} {B : ℝ≥0∞}

theorem slopeCost_nonneg (B : ℝ≥0∞) : 0 ≤ A.slopeCost q A.Λ B := by
  have hl := one_pos.trans_le A.one
  have hd := A.ηGrad_nonneg q
  have hn := A.near_nonneg q B A.one
  unfold CoreAtlas.slopeCost
  positivity

theorem remainder_point (V : M → ℝ) (hu : LocalScalar 2 u) (hb : B < ⊤) (hle : A.Bg ≤ B) :
    ∀ᵐ x ∂volume.restrict (A.zone q), ‖A.remainder q V u x‖ ≤
      ‖A.localValue q V x‖ * ‖A.localValue q u x‖ +
      A.slopeCost q A.Λ B * ‖A.localGradient q u x‖ +
      (√3 * A.Λ * 3) * ‖D₂ (A.η q) x‖ * ‖A.localValue q u x‖ := by
  let G := metricMatrix (A.chart q) g
  have hs : A.zone q ⊆ (A.chart q).target := A.image_target q
  have hc : MeasurableSet (A.zone q) := (A.closed_image q).measurableSet
  filter_upwards [ae_restrict_mem hc,ae_restrict_of_ae_restrict_of_subset hs
    (A.remainder_eq q V hu)] with x hx he
  have hη : ‖A.η q x‖ ≤ 1 := (Real.norm_of_nonneg (A.η_range q x).1).trans_le (A.η_range q x).2
  have hi := A.inverse_norm q (hs hx)
  have hl := one_pos.trans_le A.one
  have hd : ‖drift G x‖ ≤ √3 * A.Λ * (3/2 * A.Λ * A.nearCost q A.Λ B) :=
    (drift_bound G x).trans (mul_le_mul hi ((A.symbols_le q (hs hx)).trans
      (mul_le_mul_of_nonneg_left (A.near_Dg_le q hb hle (A.zone_near q hx)) (by positivity)))
      (norm_nonneg _) (by positivity))
  have hv := (drift_gradient G x (A.localGradient q u x)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hp := GraphRecovery.product_bound (A.inverseField q x) (D₁ (A.η q) x)
    (A.localGradient q u x) (D₂ (A.η q) x) (A.localValue q u x) hi (A.ηGrad_bound q x)
  rw [he]
  have hz (a : ℝ) : ‖A.η q x * a‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hη
  have ht := (hz (A.localValue q V x * A.localValue q u x)).trans_eq (norm_mul _ _)
  have ht' := (hz (∑ k, drift G x k * A.localGradient q u x k)).trans hv
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ht ht')) hp).trans_eq ?_)
  unfold CoreAtlas.slopeCost
  ring

end AtlasData
end Curvature.Weighted.Elliptic
