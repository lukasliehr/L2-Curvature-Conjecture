import Curvature.Initial.GlobalHeight.Bounds

/-!
# Global inversion of the vertical variable

Lemma 45.14, `st:fd057-1:global-height`. The unique graph gives
a global diffeomorphism and a pullback comparison with numerical
constant four, uniform in all parameters. The parameter version
`GlobalHeight.joint` uses the very same height and inverse functions.
-/

open Filter Set Matrix Manifold
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology Manifold
noncomputable section

namespace Curvature.Initial.GlobalHeight
open Parabolic.Graph (Field Label Ambient Plane)
open RicciCoordinates (Mat form)
open Sobolev (classicalGradient)

theorem global_height {Q : Mat 3} {U : Ambient → ℝ} {δ : ℝ} (h : Data Q U δ) :
    (∃! F : Label → ℝ, ContDiff ℝ ∞ F ∧ ∀ w : Label, V Q U w.2 (F w) = w.1) ∧
    (∀ s y, ‖classicalGradient (fun z => height Q U (s,z)) y‖ +
      |deriv (fun t => height Q U (t,y)) s - 1| ≤ 8/3 * δ) ∧
    (∀ w : Label, 3/2 ≤ ‖w.2‖ → height Q U w = w.1) ∧
    (∃ e : Label ≃ₘ^∞⟮𝓘(ℝ,Label),𝓘(ℝ,Ambient)⟯ Ambient,
      ⇑e = Y Q U ∧ ⇑e.symm = inverse Q U) ∧
    ∀ g : Field, (∀ x, EntireGraph.Comparable (g x)) → ∀ w d : Label,
      (1/4:ℝ) * (d.1^2 + ‖d.2‖^2) ≤
        form (g (Y Q U w)) (fderiv ℝ (Y Q U) w d) (fderiv ℝ (Y Q U) w d) ∧
      form (g (Y Q U w)) (fderiv ℝ (Y Q U) w d) (fderiv ℝ (Y Q U) w d) ≤
        4 * (d.1^2 + ‖d.2‖^2) :=
  ⟨h.unique,h.bounds,h.horizontal,⟨h.diffeo,rfl,rfl⟩,fun _ hg => h.pullback hg⟩

end Curvature.Initial.GlobalHeight
