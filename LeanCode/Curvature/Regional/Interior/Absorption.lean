import Curvature.Regional.Balance.Constants

/-!
# Absorption of the two optical inequalities

For `st:fd188-2:interior`, combine the two estimates at the same
time before absorbing the mixed product. The threshold is inclusive
and neither energy nor flux is divided out.
-/

namespace Curvature.Regional

theorem absorb {E F I C η : ℝ} (hc : 0 ≤ C) (hη : 0 ≤ η) (hs : 36*C*η ≤ 1)
    (he : E^2 ≤ 8*(I+C*η*(E^2+E*F))) (hf : F^2 ≤ 4*(I+C*η*(E^2+E*F))) :
    E^2 + F^2 ≤ 24*I := by
  have hh : E^2 + E*F ≤ 3/2 * (E^2+F^2) := by
    linarith only [sq_nonneg (E-F),sq_nonneg F]
  have h₁ := mul_le_mul_of_nonneg_left hh (mul_nonneg hc hη)
  have h₂ := mul_le_mul_of_nonneg_right hs (add_nonneg (sq_nonneg E) (sq_nonneg F))
  linarith only [h₁,h₂,he,hf]

end Curvature.Regional
