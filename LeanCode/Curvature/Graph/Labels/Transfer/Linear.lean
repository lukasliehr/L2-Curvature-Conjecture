import Curvature.Graph.Labels.Transfer.Finite

/-!
# Continuous linear selection for the graph equation

Use the sum estimate on the actual array norms. Only the continuity
proof uses the elementary cardinality comparison with the product norm.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)

set_option synthInstance.maxHeartbeats 80000
open scoped Curvature.Weighted.Elliptic

variable (rank : Index S ↪ ℕ)
variable [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (D : JacobiData Y)
variable (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
variable [MeasurableSpace Y] [BorelSpace Y]
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) {Λ : ℝ} (hc : E.Controlled g Λ)

variable (δ : ℝ)

def transferLinear : Sources S δ →ₗ[ℝ] d.atlas.Y δ where
  toFun := selected S rank D he hr d hc δ
  map_add' z v := by
    have hh : ∀ i, sourceValues S δ (z+v) i =ᵐ[(patch S i).μ]
        (sourceValues S δ z + sourceValues S δ v) i :=
      fun i => Lp.coeFn_add (z i).val.snd (v i).val.snd
    have ha := selected_ae S rank D he hr d hc δ
    refine d.atlas.y_ext δ ((ha (z+v)).trans ((transfer_congr S rank hg hh).trans ?_))
    rw [map_add]
    exact ((ha z).add (ha v)).symm.trans (d.atlas.y_add δ _ _).symm
  map_smul' c z := by
    have hh : ∀ i, sourceValues S δ (c • z) i =ᵐ[(patch S i).μ]
        (c • sourceValues S δ z) i :=
      fun i => Lp.coeFn_smul c (z i).val.snd
    have ha := selected_ae S rank D he hr d hc δ
    refine d.atlas.y_ext δ ((ha (c • z)).trans ((transfer_congr S rank hg hh).trans ?_))
    rw [map_smul]
    exact ((ha z).const_smul c).symm.trans (d.atlas.y_smul δ _ _).symm

theorem transfer_linear_bound (z : Sources S δ) :
    ‖transferLinear S rank D he hr d hc δ z‖ ≤ (transferCost S D Λ δ).toReal * ∑ i, ‖z i‖ := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (transferCost_finite S D Λ δ).ne
    (ENNReal.sum_lt_top.mpr (fun _ _ => enorm_lt_top)).ne)
      (selected_enorm S rank D he hr d hc δ z)
  rw [ENNReal.toReal_mul,ENNReal.toReal_sum (fun _ _ => enorm_ne_top)] at hh
  simpa only [toReal_enorm] using! hh

def transferCLM : Sources S δ →L[ℝ] d.atlas.Y δ :=
  (transferLinear S rank D he hr d hc δ).mkContinuous
    ((transferCost S D Λ δ).toReal * Fintype.card (Index S)) (fun z => by
      refine (transfer_linear_bound S rank D he hr d hc δ z).trans ?_
      rw [mul_assoc,← nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Pi.sum_norm_apply_le_norm z) ENNReal.toReal_nonneg)

theorem transferCLM_repr {z : Sources S δ} {q : Index S → X → ℝ}
    (h : ∀ i, sourceValues S δ z i =ᵐ[(patch S i).μ] q i) :
    d.atlas.yRepr δ (transferCLM S rank D he hr d hc δ z) =ᵐ[d.atlas.μ] transfer S rank q :=
  (selected_ae S rank D he hr d hc δ z).trans (transfer_congr S rank hg h)

theorem transferCLM_norm (z : Sources S δ) :
    ‖transferCLM S rank D he hr d hc δ z‖ ≤ (transferCost S D Λ δ).toReal * ∑ i, ‖z i‖ :=
  transfer_linear_bound S rank D he hr d hc δ z

end Curvature.Graph.Labels
