import Curvature.Showcase.Leaves.Size
import Curvature.Showcase.Result.Inputs

/-!
# The slice quantities of matching developments

For a development of the showcase and a smooth development of the library that match, the curvature
norms, the norm of `∇k` and the volume radius of the slices agree at every time of `[0,T]`. The
initial data have the same volume radius as well.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Result

theorem initial_radius (D : InitialData.{u}) (h : D.Good) :
    volumeRadius D.g = Curvature.volumeRadius (D.toMaximal h).metric 1 :=
  haveI : BorelSpace D.S := ⟨rfl⟩
  volumeRadius_eq D.g h.metric

variable (hQ₃ : SpacetimeInputs.{u,v,w,z}) {D : InitialData.{u}} {h : D.Good} {T : ℝ}
    {E : Development D T} {𝒟 : SmoothDevelopment.{u,v,w,z} (D.toMaximal h)} (R : Matches E 𝒟)

include R

theorem radius_eq (s : 𝒟.J) : volumeRadius (E.g s.val) = 𝒟.radius s :=
  haveI : BorelSpace D.S := ⟨rfl⟩
  R.radius_eq s

include hQ₃

theorem secondForm_eq (s : 𝒟.J) : E.secondForm s.val = 𝒟.derivativeSize s :=
  haveI : BorelSpace D.S := ⟨rfl⟩
  hQ₃.secondForm_eq R s

theorem curvature_eq (hT : 0 < T) (s : 𝒟.J) (j : ℕ) : E.curvature j s.val = 𝒟.N j s :=
  haveI : BorelSpace D.S := ⟨rfl⟩
  hQ₃.curvature_eq R 𝒟.clock hT s j

end Curvature.Showcase.Result
