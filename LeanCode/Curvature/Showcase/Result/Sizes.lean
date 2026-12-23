import Curvature.Showcase.Data.Initial
import Curvature.Showcase.Leaves.SecondForm

/-!
# The second form and the volume radius of matching developments

If a development of the showcase and a smooth development of the library match, then the norm of
`∇k` and the volume radius of the slices agree at every time of `[0,T]`, also at both caps. The
initial data have the same volume radius as well.
-/

open Set

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase

theorem InitialData.radius_eq (D : InitialData.{u}) (h : D.Good) :
    volumeRadius D.g = Curvature.volumeRadius (D.toMaximal h).metric 1 :=
  volumeRadius_eq D.g h.metric

namespace Matches

variable {D : InitialData.{u}} {h : D.Good} {T : ℝ} {E : Development D T}
    {𝒟 : SmoothDevelopment.{u,v,w,z} (D.toMaximal h)} (R : Matches E 𝒟) (s : 𝒟.J)

include R

theorem secondForm_eq : E.secondForm s = 𝒟.derivativeSize s :=
  Represents.secondForm_eq R s

theorem radius_eq : volumeRadius (E.g s) = 𝒟.radius s :=
  Represents.radius_eq R s

end Matches

end Curvature.Showcase
