import Curvature.Weighted.Elliptic.Recovery.Weak

/-!
# A single cutoff for a prescribed compact set and clearance

For `sc:weighted-elliptic:local-recovery`, choose the cutoff and
its gradient bound before introducing any coefficients or equation.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Mat density)
open Sobolev (classicalGradient)

namespace Recovery

open Metric
open Curvature.Elliptic.DifferenceQuotient (plateau gradient_smooth)

structure Cutoff (K : Set X) (r : ℝ) where
  η : X → ℝ
  M : ℝ
  nonneg : 0 ≤ M
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  cover : K ⊆ plateau η
  supported : tsupport η ⊆ thickening (r/8) K
  range : ∀ x, η x ∈ Icc (0:ℝ) 1
  bound : ∀ x ∈ tsupport η, ‖Curvature.Elliptic.DifferenceQuotient.gradient η x‖ ≤ M

variable {K : Set X} {r : ℝ}

theorem cutoff (hc : IsCompact K) (hr : 0 < r) : Nonempty (Cutoff K r) := by
  obtain ⟨η,hη,hb,hk,ht,⟨W,hw,hs,he⟩,_⟩ :=
    euclidean_cutoff (hc.cthickening (r := r/16)) isOpen_thickening
      (cthickening_subset_thickening' (by positivity : 0 < r/8) (by linarith : r/16 < r/8) K)
  have hp : K ⊆ plateau η := (self_subset_cthickening _).trans (hs.trans
    (interior_maximal (show W ⊆ {x | η x = 1} from fun _ hx => he _ hx) hw))
  obtain ⟨M,hM⟩ := hk.isCompact.exists_bound_of_continuousOn
    (gradient_smooth hη).continuous.continuousOn
  exact ⟨η,max 0 M,le_max_left _ _,hη,hk,hp,ht,hb,fun x hx =>
    (hM x hx).trans (le_max_right _ _)⟩

theorem Cutoff.expanded (c : Cutoff K r) (hr : 0 < r) :
    cthickening (r/8) (tsupport c.η) ⊆ cthickening (r/2) K := by
  have hs := c.supported.trans (thickening_subset_cthickening _ _)
  have h : 0 ≤ r/8 := by positivity
  exact (cthickening_subset_of_subset _ hs).trans ((cthickening_cthickening_subset h h K).trans
    (cthickening_mono (by linarith) K))

end Recovery
end Curvature.Weighted.Elliptic
