import Curvature.Graph.Intrinsic.Bounds.Hessian
import Curvature.Graph.Ordered.Uniform
import Curvature.Graph.Ordered.Geometry.First

/-!
# Second-form size on the common ordered rectangle

Use the radius of the entire rectangle for the uniform bound
in `st:a15-induced:persistence`. The chosen weight and atlas
are fixed before the envelope cost is evaluated.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (metric matrix path maximum)
open Labels (patch working extended)
open Ordered (Parameters)
open SmoothMap (height rep)
open Rectangle (pair)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    (p : Parameters Z) (O : Output Z P) (α : ι) (i : Strip.Index Z)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

def secondCost (B : ℕ → ℝ) :=
  ENNReal.ofReal (CoefficientFormula.cost Z) *
    (ENNReal.ofReal (Labels.constant Z.selection p.D p.range Z.c.C) *
      ENNReal.ofReal p.ρ₁ + envelopeCost Z B 0)

omit [NoncompactSpace Y] in
theorem secondCost_finite (B : ℕ → ℝ) : secondCost p B < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,envelopeCost_finite Z B 0⟩)

omit [NoncompactSpace Y] in
theorem secondCost_congr {B B' : ℕ → ℝ}
    (h : ∀ a, 3 ≤ a → a ≤ envelopeDepth 0 → B a = B' a) : secondCost p B = secondCost p B' := by
  unfold secondCost
  rw [envelopeCost_congr Z 0 h]

theorem second_on_rectangle (d : p.D.Member (P.metric α) (P.k α))
    {t : ℝ} {u : p.D.core.XSpace p.σ}
    (hz : pair t u ∈ Rectangle.openSet _ (Ordered.T Z/4) p.ρ₁)
    (hf : ContDiffOn ℝ 2 (height Z.selection p.D p.range d i (pair t u))
      (working Z.selection i)) :
    eLpNorm (second O α i (height Z.selection p.D p.range d i (pair t u))) 2
      (patch Z.selection i).μ ≤ secondCost p B := by
  let f := height Z.selection p.D p.range d i (pair t u)
  let v := Labels.read Z.selection i (rep p.D p.range d u)
  let H := Weighted.hessian (working Z.selection i) v
  have hm : AEStronglyMeasurable H (patch Z.selection i).μ :=
    (SmoothMap.chart_local Z.selection p.D p.range d i u).hessian_local.aestronglyMeasurable
  have hj (x) (hx : x ∈ working Z.selection i) :=
    Ordered.first_jet Z p.D p.range d (Z.atlas P α).1 hz i (Labels.working_sub Z.selection i hx)
  have he := hessian_agrees α i p.D p.he p.hr p.range d (pair t u) hf
  have h₂ := second_bound O α i (f := f) (fun x hx => (hj x hx).1)
    (fun x hx => (hj x hx).2.2.2.le) hm.norm he
  rw [eLpNorm_norm] at h₂
  have hu : ‖u‖ₑ ≤ ENNReal.ofReal p.ρ₁ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (show ‖u‖ < p.ρ₁ from hz.2).le
  exact h₂.trans (mul_le_mul_right (add_le_add
    ((hessian_bound α i p.D p.he p.hr p.range d (pair t u)).trans
      (mul_le_mul_right hu _)) le_rfl) _)

end Curvature.Graph.Intrinsic
