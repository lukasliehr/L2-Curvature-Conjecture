import Curvature.Extension.Classical.Interior.Shells
import Curvature.Extension.Classical.Interior.Basic
import Curvature.Extension.Radial.Homogeneous

/-!
# Interior multiplier and its commutator with an ordered derivative
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Classical.Interior

def localMultiplier (H : Shell) (t s : ℝ) (χ : Radial.Transition) (R : ℝ)
    (a : Radial.Dir) (x : X) := H.lowCut t s x * Radial.theta χ a (R • x)

def commutator (H : Shell) (t s : ℝ) (χ : Radial.Transition) (R : ℝ)
    (a : Radial.Dir) {m : ℕ} (σ : Fin m → X) (u : X → SourceValue) :=
  jet σ (fun x => localMultiplier H t s χ R a x • u x) -
    (fun x => localMultiplier H t s χ R a x • jet σ u x)

theorem localMultiplier_smooth (H : Shell) (t s : ℝ) (χ : Radial.Transition) (R : ℝ)
    (a : Radial.Dir) : ContDiff ℝ ∞ (localMultiplier H t s χ R a) :=
  (H.lowCut_smooth t s).mul ((Radial.theta_smooth χ a).comp
    (by change ContDiff ℝ ∞ (fun x : X => R • x); fun_prop))

end Curvature.Extension.Classical.Interior
