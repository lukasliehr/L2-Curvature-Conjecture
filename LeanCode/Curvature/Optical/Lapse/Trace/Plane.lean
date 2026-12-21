import Curvature.Optical.Lapse.Trace.Area
import Curvature.Optical.Lapse.Trace.Array

/-!
# The fourth-power estimate in a second global coordinate chart

For `st:first-optical:connection-lapse:trace` and
`st:a2-regional-fill:sections`, use the actual Gram density of the
section and the original volume. The supplied bound need only control
the derivative on the normal coordinate lines of the second chart.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Lapse
open Harmonic (X)
open Bel.Phase (Plane split)
open SpatialCap (Comparable)
open ScalarRegion.MetricNorm (measure)
local notation "S" => 𝓘(ℝ,X)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : X → E} {D : X → ℝ} {K : ℝ} {G : X → Chart.Form X}

theorem parameter_curve (y : X ≃ₘ^∞⟮S,S⟯ X) (hu : ContDiff ℝ 1 u)
    (s : ℝ) (w : Plane) :
    deriv (fun t => u (parameter y t w)) s =
      fderiv ℝ u (parameter y s w) (fderiv ℝ y.symm (split (s,w)) (split (1,0))) := by
  have hd := (contMDiff_iff_contDiff.mp y.symm.contMDiff).differentiable (by simp)
  have he : HasDerivAt (fun t : ℝ => (t,w)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s w)
  exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
    ((hd _).hasFDerivAt.comp_hasDerivAt s (split.hasFDerivAt.comp_hasDerivAt s he))).deriv

theorem plane_four (y : X ≃ₘ^∞⟮S,S⟯ X) (hK : 1 ≤ K)
    (hs : ∀ x v w, G x v w = G x w v) (hg : ∀ x, Comparable K (G x))
    (hc : ∀ z, Comparable K (pullForm (fderiv ℝ y.symm z) (G (y.symm z))))
    (hu : ContDiff ℝ 1 u) (hi : eLpNorm u 6 (measure G) < ⊤)
    (hD : Measurable D)
    (hd : ∀ s w, ‖fderiv ℝ u (parameter y s w)
      (fderiv ℝ y.symm (split (s,w)) (split (1,0)))‖ ≤ √K * D (parameter y s w))
    (v : ℝ) :
    (∫⁻ x, ‖u x‖ₑ ^ 4 ∂area y G v) ≤
      4 * ENNReal.ofReal K ^ 3 * eLpNorm u 6 (measure G) ^ 3 * eLpNorm D 2 (measure G) := by
  have hΦ := y.symm.continuous.measurable.comp split.continuous.measurable
  have hh (w : Plane) : ContDiff ℝ 1 (fun s => u (parameter y s w)) :=
    hu.comp (((contMDiff_iff_contDiff.mp y.symm.contMDiff).of_le (by simp)).comp
      (split.contDiff.comp (contDiff_id.prodMk contDiff_const)))
  have ht (s w) : ‖deriv (fun t => u (parameter y t w)) s‖ ≤ √K * D (parameter y s w) :=
    (congrArg norm (parameter_curve y hu s w)).trans_le (hd s w)
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have H := array_trace (u := u) hΦ hK (volume_le y G hK hs hg hc)
    (area_le y G hK hs hc) hp (by norm_num : (2:ℝ) ≤ 4) hu.continuous.norm.measurable
    (by norm_num; exact hi) hD.aemeasurable hh ht v
  norm_num [show (4:ℝ)-1 = 3 by norm_num] at H
  exact H

end Curvature.Optical.Lapse
