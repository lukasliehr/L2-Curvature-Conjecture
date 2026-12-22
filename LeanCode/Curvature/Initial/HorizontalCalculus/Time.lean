import Curvature.Initial.HorizontalCalculus.Time.Slice
import Curvature.Initial.ForcedStrip.Measurable
import Curvature.Initial.ForcedStrip.FirstNormal.Half.Q
import Curvature.Initial.ForcedStrip.Forcing.Weak

/-!
# Mixed half-order time estimate

Part (P2) of `st:fd062-2:products`. Finite right-hand mixed
norms give the two horizontal classes almost everywhere. The
time derivative itself is measured using its continuous graph
representative, with the actual endpoint jets.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip (Regular)
open ForcedStrip.Norms (leafH mixedH timeLp timeMeasure)
open ForcedStrip.Forcing (finite_time_ae)
open IncomingMultipliers (embed)

namespace Time
variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere}
    {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ)

include hφ in
theorem time_continuous : ContinuousOn (fun z : Label => F.timePartial w φ z.1 z.2) (box 2) := by
  have hc : ContDiffOn ℝ ∞ (φ ∘ F.X w) (box 2) := by
    intro z hz
    exact (HorizontalDerivatives.smooth_within
      (ForcedStrip.Leaf.smooth_of_regular hφ z.1) (HorizontalDerivatives.mem F w hz.1 z.2)).comp z
      (F.smooth_X w _ hz) (fun _ hw => F.mem w hw)
  have he := hc.continuousOn_fderivWithin (Continuity.box_unique (by norm_num : (-2:ℝ) < 2)) (by simp)
  refine (he.clm_apply (continuousOn_const (c := ((1:ℝ),(0:Plane))))).congr ?_
  rintro ⟨s,y⟩ hz
  have hd := (hc.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have hm : MapsTo (fun t => (t,y)) (times 2) (box 2) := fun _ h => ⟨h,trivial⟩
  exact (hd.comp_hasDerivWithinAt s
    (((hasDerivAt_id' s).prodMk (hasDerivAt_const s y)).hasDerivWithinAt) hm).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) _ hz.1)

include hφ in
theorem time_measurable :
    AEMeasurable (fun s => size (1/2) (embed (F.timePartial w φ s))) timeMeasure := by
  have hc := Complex.continuous_ofReal.comp_continuousOn (time_continuous hφ)
  have hs := ForcedStrip.Measurable.slab hc (1/2)
  exact aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    (lowerSemicontinuous_restrict_iff.mpr hs).measurable

def cost (C d : ℝ) := max C (2*C*d^2)

theorem measurable_of_finite {u : ℝ → ℝ≥0∞} (h : timeLp 2 u < ⊤) :
    AEMeasurable u timeMeasure := by
  rw [timeLp] at h
  split_ifs at h with hu
  · exact hu
  exact (lt_irrefl _ h).elim

include hφ in
theorem estimate (h : ∀ s ∈ times 2, LeafData C ε d g F w s) {CL : ℝ} (hC : cost C d ≤ CL)
    (hn : mixedH F w 2 (1/2) (F.nScalar g w φ) < ⊤) (hp : mixedH F w 2 2 φ < ⊤) :
    F.timeHalf w φ ≤ ENNReal.ofReal CL *
      (mixedH F w 2 (1/2) (F.nScalar g w φ) + ENNReal.ofReal ε * mixedH F w 2 2 φ) := by
  have h₀ := h 0 (by norm_num [times])
  have he := zero_le_one.trans h₀.one
  have hu := ForcedStrip.FirstNormal.Half.time_sum (time_measurable hφ)
    (measurable_of_finite hn) (measurable_of_finite hp)
    (A := ENNReal.ofReal C) (B := ENNReal.ofReal (2*C*d^2*ε))
  refine (hu ?_).trans ?_
  · filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
      finite_time_ae hn,finite_time_ae hp] with s hs h₁ h₂
    exact slice_bound (h s hs) hφ h₁ h₂
  rw [mul_add (ENNReal.ofReal CL),← mul_assoc (ENNReal.ofReal CL),ENNReal.ofReal_mul
    (by positivity : 0 ≤ 2*C*d^2)]
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (max_le_iff.mp hC).1) _)
    (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (max_le_iff.mp hC).2) _) _)

end Time

end Curvature.Initial.HorizontalCalculus
