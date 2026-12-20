import Curvature.Harmonic.Difference

/-!
# Components of a localized scalar jet

For `sc:harmonic:ricci-flat-smooth`, keep the two mixed product terms
separate. The first index of the Hessian is the outer derivative.
-/

noncomputable section

namespace Curvature.RicciCoordinates.Difference

def cutoffFirst (η f : Scalar) (F : Fin 3 → Scalar) (a : Fin 3) (x : X 3) : ℝ :=
  η x * F a x + part a η x * f x

def cutoffSecond (η f : Scalar) (F : Fin 3 → Scalar) (H : Fin 3 → Fin 3 → Scalar)
    (a b : Fin 3) (x : X 3) : ℝ :=
  η x * H a b x + part a η x * F b x + (part b η x * F a x + part a (part b η) x * f x)

end Curvature.RicciCoordinates.Difference
