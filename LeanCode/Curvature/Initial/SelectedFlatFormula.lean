import Curvature.Initial.SelectedFlatFormula.Rows

/-!
# The inverse coefficients at zero

Final Fourier formula in theorem 68.8. The only position transform here
is that of the L² class obtained by taking the absolute derivative.
-/

noncomputable section

namespace Curvature.Initial.SelectedFlatFormula
open FIO (H frequency)
open FIO.Spectral (Energy)
open FIO.Homogeneous (absolute)
open EnergyMap (J₁)
open SelectedUnscaled (Q inverse cF cF_ne J₁_Q Q_inverse)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {D : Inversion.Data SelectedFlat.metric SelectedFlat.metric Inversion.flat (3/2)}
    (r : CauchyRows.Rows D 4)

theorem forward (h : H) :
    frequency (J₁ (Q r h) 0) = (cF:ℂ) • (h 0 + h 1) ∧
    frequency (J₁ (Q r h) 1) = (cF:ℂ) • (h 0 - h 1) := by
  rw [J₁_Q]
  change frequency ((cF:ℂ) • r.A h 0) = _ ∧ frequency ((cF:ℂ) • r.A h 1) = _
  rw [map_smul,map_smul,(rows r h).1,(rows r h).2]
  exact ⟨rfl,rfl⟩

theorem inverse_formula (z : Energy) (σ : Inversion.Sign) :
    inverse r z (if σ.val = 1 then 0 else 1) =
      (2 * (cF:ℂ))⁻¹ • (frequency (absolute z.fst) +
        (Complex.I * (σ.val:ℂ)) • frequency z.snd) := by
  have hh := forward r (inverse r z)
  rw [Q_inverse,EnergyMap.J₁_position,EnergyMap.J₁_velocity,map_smul] at hh
  have hn : 2 * (cF:ℂ) ≠ 0 := mul_ne_zero (by norm_num) cF_ne
  rcases σ.property with hs | hs
  · rw [hs,if_neg (by norm_num : (-1:ℝ) ≠ 1),Complex.ofReal_neg,Complex.ofReal_one,
      mul_neg,mul_one,neg_smul,hh.1,hh.2]
    conv_lhs => rw [← inv_smul_smul₀ hn (inverse r z 1)]
    congr 1
    module
  rw [hs,if_pos rfl,Complex.ofReal_one,mul_one,hh.1,hh.2]
  conv_lhs => rw [← inv_smul_smul₀ hn (inverse r z 0)]
  congr 1
  module

end Curvature.Initial.SelectedFlatFormula
