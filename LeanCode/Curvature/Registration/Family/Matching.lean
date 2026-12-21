import Curvature.Registration.Family.Matching.Pullback
import Curvature.Registration.Family.Physical
import Curvature.Terminal.Cap.Small

/-!
# Matching the actual selected cap with the reference at scale r

For `st:fm188-1:family` and `st:a2-registered-family:windows`,
the cut has exactly the prescribed terminal data. Both scale
factors cancel the two chart differentials on the same unit patch.
The signed second form uses the reversed future normal.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.StripWindow
open Harmonic (X)
open Extension.Classical (Choices Setup ReferenceData)
open Extension.Classical.Final (metricField)
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ η M cStar : ℝ} (W : StripWindow K v₀)
    {c : Choices} {s : Setup c} {Z : ReferenceData s}
    {q : W.Original W.b} {χ : OpenPartialHomeomorph (W.Original W.b) X}

theorem matching (H : Terminal.Cap.Patch s cStar η (W.dev.datum W.b) q W.harmonicScale χ Z)
    (B : SignedWitness true M η) (hB : B.For Z) : StripChart W B.R q χ := by
  let L := W.dev.datum W.b
  have he : inducedField S S B.R.ι (B.R.γ (UnitTime.zero true)) =
      fun x => (1:ℝ) • metricField Z.g ((4:ℝ) • x) := by
    simp only [one_smul]
    exact hB.cap.metric
  have hm : (1:ℝ)/16 * (W.harmonicScale^2)⁻¹ = (W.r^2)⁻¹ := by
    unfold harmonicScale
    ring
  have hk : (4:ℝ)/16 * W.harmonicScale⁻¹ = W.r⁻¹ := by
    unfold harmonicScale
    ring
  refine ⟨H.chart.center,H.chart.origin,H.chart.chart,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 40))).trans
      H.chart.target,?_,?_⟩
  · intro x hx
    refine (Family.quarter_pullback (W := W) (R := B.R) H.chart.chart 1 Z.g
      ((W.harmonicScale^2)⁻¹ • L.g) (B.R.γ (UnitTime.zero true)) he H.first x hx).trans ?_
    change ((1:ℝ)/16) • ((W.harmonicScale^2)⁻¹ • L.g x) = (W.r^2)⁻¹ • L.g x
    rw [smul_smul,hm]
  · intro x hx
    refine (Family.quarter_pullback (W := W) (R := B.R) H.chart.chart 4 Z.k
      (W.harmonicScale⁻¹ • L.k) (B.R.k (UnitTime.zero true)) hB.cap.second H.second x hx).trans ?_
    change ((4:ℝ)/16) • (W.harmonicScale⁻¹ • L.k x) = W.r⁻¹ • L.k x
    rw [smul_smul,hk]

end Curvature.Registration.StripWindow
