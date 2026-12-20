import Curvature.Harmonic.LimitNotation.Norms

/-!
# Mixed convergence for coordinate changes

For `st:fd019-2:compose-cutoff` and `st:fm019-3:euclidean-data`, state
convergence for each of the finitely many ordered derivative arrays.
The differences below are taken before applying classical derivatives.
The relevant maps are smooth on a neighbourhood of the closed set.
-/

open Filter MeasureTheory
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Harmonic

open LimitNotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Mixed (O : Set X) (f : ℕ → X → E) (u : X → E) : Prop where
  sup : ∀ j ≤ 2, Tendsto (fun n => Sobolev.Morrey.supSize O
    (classicalArray j (f n - u))) atTop (𝓝 0)
  two : ∀ j ≤ 3, Tendsto (fun n => eLpNorm (classicalArray j (f n - u))
    2 (volume.restrict O)) atTop (𝓝 0)

end Curvature.Harmonic
