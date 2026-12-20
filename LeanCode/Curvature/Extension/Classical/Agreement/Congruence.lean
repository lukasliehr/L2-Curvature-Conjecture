import Curvature.Extension.Classical.Coupled

/-!
# Comparing Cartesian expressions at two points

The comparisons only use the derivatives which occur in the constraint
formulas. They apply with different derivative operators on the two sides,
allowing both translations and restriction to smooth data.
-/

open Filter MeasureTheory Set

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

theorem christoffel_congr_at {g g' : X → Matrix3} {d d' : Partial} {x x' : X}
    (hg : g x = g' x')
    (hd : ∀ i j l, d i (fun y => g y j l) x = d' i (fun y => g' y j l) x') (a i j : Spatial) :
    christoffel d g a i j x = christoffel d' g' a i j x' := by
  simp only [christoffel, hg, hd]

theorem PhiRaw_congr_at {z : Correction} {b : P} {g k : X → Matrix3} {d : Partial} {x x' : X}
    (hg : metric z b x = g x') (hk : joinedK z b x = k x')
    (hΓ : ∀ a i j, christoffel weakD (metric z b) a i j x = christoffel d g a i j x')
    (h₁ : ∀ i j l, weakD i (christoffel weakD (metric z b) i j l) x =
      d i (christoffel d g i j l) x')
    (h₂ : ∀ i j l, weakD j (christoffel weakD (metric z b) i i l) x =
      d j (christoffel d g i i l) x')
    (h₃ : ∀ i j l, weakD i (fun y => joinedK z b y j l) x = d i (fun y => k y j l) x') :
    PhiRaw z b x = WithLp.toLp 2
      (scalarCurvature d g x' - normKsq g k x', divergence d g k x') := by
  simp only [PhiRaw, scalarCurvature, normKsq, divergence, hg, hk, hΓ, h₁, h₂, h₃]

end Curvature.Extension.Classical
