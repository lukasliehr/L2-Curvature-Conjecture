import Curvature.Graph.Labels.Transfer.Classes
import Curvature.Graph.Labels.Transfer.Partition
import Curvature.Graph.Labels.Transfer.Weight
import Curvature.Weighted.Elliptic.Source.Uniform

/-!
# Scalar transfer with the shifted weight

The partition-source comparison at δ − 2 has physical exponent
1/2 − δ. The cost uses only the fixed layout, the auxiliary
atlas, their ellipticity bounds and the chosen shift.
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

theorem piece_repr (rank : Index S ↪ ℕ) (q : Index S → X → ℝ)
    {i : Index S} {x : X} (hx : x ∈ label S i '' piece S rank i) :
    transfer S rank q ((label S i).symm x) = q i x := by
  obtain ⟨hy,ht⟩ := piece_left S rank hx
  rw [transfer_piece S rank q hy,(label S i).right_inv (working_target S i ht)]

section
variable (rank : Index S ↪ ℕ)
variable [IsManifold I ∞ Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : BilinearField I Y} (hg : IsRiemannian I g)

variable {Λ : ℝ} (hc : E.Controlled g Λ)
include hc in
theorem transfer_four (q : Index S → X → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (q i) (patch S i).μ) :
    eLpNorm (transfer S rank q) 4 (volumeMeasure hg) ≤
      density Λ 4 * ∑ i, eLpNorm (q i) 4 (patch S i).μ := by
  have hh := physical_bound S rank hg hc (s := 4) (K := 1) (by norm_num)
    (transfer_measurable S rank hg hm) q (fun i x hx => by
      rw [piece_repr S rank q hx,one_mul])
  rwa [ENNReal.ofReal_one,mul_one] at hh
end

variable (rank : Index S ↪ ℕ)
variable [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (D : JacobiData Y)
variable (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
def transferCost (Λ δ : ℝ) :=
  1 + (D.core.sourceCost D.Λ (δ-2) * (density Λ 2 * ENNReal.ofReal (weightCap S D (1/2-δ))) +
    density Λ 4)

theorem transferCost_ge (Λ δ : ℝ) : 1 ≤ transferCost S D Λ δ := le_self_add

theorem transferCost_finite (Λ δ : ℝ) : transferCost S D Λ δ < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (D.core.sourceCost_finite D.Λ (δ-2))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),ENNReal.ofReal_lt_top⟩⟩

variable [MeasurableSpace Y] [BorelSpace Y]
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) {Λ : ℝ} (hc : E.Controlled g Λ)

include he hr hc in
theorem transfer_two (β : ℝ) (q : Index S → X → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (q i) (patch S i).μ) :
    eLpNorm (fun y => D.core.w y ^ β * transfer S rank q y) 2 d.atlas.μ ≤
      density Λ 2 * ENNReal.ofReal (weightCap S D β) *
        ∑ i, eLpNorm ((patch S i).weighted β (q i)) 2 (patch S i).μ := by
  have hw : Continuous (fun y => D.core.w y ^ β) :=
    D.core.w_smooth.continuous.rpow_const (fun y => .inl (D.core.w_pos y).ne')
  refine physical_bound S rank hg hc (by norm_num)
    (hw.aestronglyMeasurable.mul (transfer_measurable S rank hg hm)) _ ?_
  intro i x hx
  rw [Pi.mul_apply,piece_repr S rank q hx]
  exact geometric_product S D he hr β i _ (piece_left S rank hx).2

include he hr hc in
theorem transfer_bound (δ : ℝ) (q : Index S → X → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (q i) (patch S i).μ) :
    d.atlas.yNorm δ (transfer S rank q) ≤
      transferCost S D Λ δ * ∑ i, (patch S i).size (1/2-δ) 2 (q i) := by
  have ha := d.atlas.source_bound (δ-2) (transfer_measurable S rank hg hm)
  rw [show -(δ-2)-3/2 = 1/2-δ by ring] at ha
  have h₂ := ha.trans (mul_le_mul_right (transfer_two S rank D he hr d hc (1/2-δ) q hm) _)
  have h₄ := transfer_four S rank hg hc q hm
  rw [← mul_assoc] at h₂
  refine (add_le_add h₂ h₄).trans ?_
  rw [transferCost,add_mul,add_mul]
  refine le_trans ?_ le_add_self
  apply add_le_add
  · apply mul_le_mul_right
    exact Finset.sum_le_sum fun _ _ => le_self_add
  · apply mul_le_mul_right
    exact Finset.sum_le_sum fun _ _ => le_add_self

end Curvature.Graph.Labels
