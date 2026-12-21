import Curvature.Graph.SmoothMap.Labels
import Curvature.Graph.SmoothMap.Rows

/-!
# The admissible open rectangle

The same rectangle is used in each working chart. In addition to
the separate clock and radius inequalities, retain the bound for
the sum norm of the parameter and height.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap

open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
open Labels (read working extended patch larger label)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member hg k) (hc : E.Controlled g Λ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem radius_pos {T p C : ℝ} (hT : 0 < T) (hp : 0 < p) (hC : 1 ≤ C) :
    0 < radius T p C :=
  div_pos (lt_min (by positivity) hp) (zero_lt_one.trans_le hC)

abbrev Parameter (D : JacobiData Y) (δ : ℝ) := Rectangle.Domain (D.core.XSpace δ)

def chartRadius (Λ T l : ℝ) := radius T l (Labels.constant S D hd Λ)

def rectangle (Λ T l : ℝ) :=
  Rectangle.openSet (D.core.XSpace δ) (T/4) (chartRadius S D hd Λ T l)

theorem rectangle_open (Λ T l : ℝ) : IsOpen (rectangle S D hd Λ T l) :=
  Rectangle.openSet_open _ _ _

theorem rectangle_zero (Λ : ℝ) {T l : ℝ} (hT : 0 < T) (hl : 0 < l) :
    0 ∈ rectangle S D hd Λ T l := by
  change |(0:ℝ)| < T/4 ∧ ‖(0 : D.core.XSpace δ)‖ < _
  rw [abs_zero,norm_zero]
  exact ⟨by positivity,radius_pos hT hl (Labels.one_le_constant S D hd Λ)⟩

theorem admissible {T l : ℝ} (hT : 0 < T) (hl : 0 < l) (i : Labels.Index S) :
    Admissible (input S D he hr hd d hc i) (rectangle S D hd Λ T l)
      (jetDomain T l) (T/4 + chartRadius S D hd Λ T l) where
  openU := rectangle_open _ _ _ _ _ _
  convexU := Rectangle.openSet_convex _ _ _
  zero := rectangle_zero S D hd Λ hT hl
  openV := jetDomain_open _ _
  convexV := jetDomain_convex _ _
  permitted z hz x hx := by
    obtain ⟨ht,hp⟩ := input_open S D he hr hd d hc i T l hz hx
    exact ⟨ht.trans (by linarith),hp⟩
  bound z hz := by
    rw [WithLp.prod_norm_eq_of_L1,Real.norm_eq_abs]
    exact add_le_add hz.1.le hz.2.le

end Curvature.Graph.SmoothMap
