import Curvature.Showcase.Data.Initial
import Curvature.Showcase.Spacetime.Curvature

/-!
# The curvature norms of matching developments

If a development of the showcase and a smooth development of the library match, then the norms
`‖𝐃ʲ𝐑‖` of the showcase are the norms `N_j` of the library at every time, also at both caps.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Matches

variable {D : InitialData.{u}} {h : D.Good} {T : ℝ} {E : Development D T}
    {𝒟 : SmoothDevelopment.{u,v,w,z} (D.toMaximal h)}

theorem curvature_eq (R : Matches E 𝒟) (hT : 0 < T) (j : ℕ) (s : 𝒟.J) :
    E.curvature j s = 𝒟.N j s :=
  Represents.curvature_eq R 𝒟.clock hT s j

end Curvature.Showcase.Matches
