import Curvature.Parabolic.Composition.Jet
import Curvature.Parabolic.Fourier.Components.Physical

/-!
# Physical and Fourier components of the ordered Hessian

The two indices keep the same order as the coefficient array.
The squared symbol counts both orders of the mixed derivative.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {s t : ℝ}

theorem D2Of_frequency (h : s+2 ≤ t) (u : H t) (i j : Fin 2) :
    (disassemble s 2 (Fin 2 × Fin 2) (D2Of h u) (i,j)).val.frequency =ᵐ[volume]
      fun ξ => (2 * π * Complex.I) • (ξ i •
        ((2 * π * Complex.I) • (ξ j • u.val.frequency ξ))) := by
  let h' : s+1+1 ≤ t := by linarith
  let w := realLower h' 2 ℝ u
  rw [D2Of_entry]
  filter_upwards [D1_frequency (s := s) i (D1 (s+1) j w),D1_frequency (s := s+1) j w,
    realLower_frequency h' u] with ξ h₁ h₂ h₃
  change w.val.frequency ξ = _ at h₃
  rw [h₁,h₂,h₃]

theorem D2Of_weak (hs : 0 ≤ s) (h : s+2 ≤ t) (u : H t) (i j : Fin 2) :
    Sobolev.HasWeakDeriv volume ⊤ [axis i,axis j] (Hs.realPhysical (by linarith : 0 ≤ t) u)
      (fun x => Hs.realPhysical hs (D2Of h u) x (i,j)) := by
  have hw := (D2Of_entry_weak hs h u i j).congr EventuallyEq.rfl
    (ae_restrict_of_ae (disassemble_physical hs (D2Of h u) (i,j)))
  exact hw.perm (List.Perm.swap _ _ [])

theorem D2_symbol (ξ : Domain 2) :
    (∑ i, ∑ j, (2 * π)^4 * (ξ i)^2 * (ξ j)^2) =
      (4 * π^2 * ‖ξ‖^2)^2 ∧
    (4 * π^2 * ‖ξ‖^2)^2 ≤ (weight ξ ^ 2)^2 := by
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    ring
  · rw [Sobolev.weight_sq]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _

end Curvature.Parabolic
