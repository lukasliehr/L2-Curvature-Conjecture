import Curvature.Einstein.Ricci.Within
import Curvature.Exterior.Rescale.Data

/-!
# Rescaling the connection and curvature up to the time faces

Lemma 70.5 (`st:fd094-1:rescale`). These component formulas use the
within-derivatives of the metric, so they apply at both time faces
without extending the equations off the interval. Each differentiated
slot contributes one length scale.
-/

open Set
open scoped Matrix.Norms.L2Operator

namespace Curvature.Exterior.Rescale

open Einstein (X SpatialVector Sym jetWithin ΓWithin)
open Einstein.BottomConstraints (domain)
open Sobolev (axis)

variable (G : X → Sym 4) {R S : ℝ} (hS : 0 < S) (hR : 0 < R)
    (c : SpatialVector) {z : X} (hz : z ∈ domain (S / lengthScale R) univ)

include hS hR hz

private theorem jet_entry (a i j : Fin 4) :
    (jetWithin (domain (S / lengthScale R) univ) (G ∘ placement R c) z a).val i j =
      lengthScale R * (jetWithin (domain S univ) G (placement R c z) a).val i j := by
  rw [jetWithin,derivativeWithin G hS hR c hz]
  rfl

theorem gammaWithin (k i j : Fin 4) :
    ΓWithin (domain (S / lengthScale R) univ) (G ∘ placement R c) k i j z =
      lengthScale R * ΓWithin (domain S univ) G k i j (placement R c z) := by
  unfold ΓWithin Einstein.christoffel RicciCoordinates.G
  conv_rhs => rw [mul_left_comm,Finset.mul_sum]
  refine congrArg ((1/2:ℝ) * ·) (Finset.sum_congr rfl fun l _ => ?_)
  simp only [RicciCoordinates.L,Einstein.jetArray,jet_entry G hS hR c hz,Function.comp_apply]
  ring

private theorem gamma_derivative (k i j a : Fin 4) :
    fderivWithin ℝ (ΓWithin (domain (S / lengthScale R) univ) (G ∘ placement R c) k i j)
        (domain (S / lengthScale R) univ) z (axis a) =
      lengthScale R ^ 2 *
        fderivWithin ℝ (ΓWithin (domain S univ) G k i j) (domain S univ) (placement R c z)
          (axis a) := by
  let D := domain (S / lengthScale R) univ
  let H := ΓWithin (domain S univ) G k i j
  have hu := Einstein.BottomConstraints.domain_unique (div_pos hS (scale_pos hR)) isOpen_univ z hz
  have he : EqOn (ΓWithin D (G ∘ placement R c) k i j)
      (lengthScale R • (H ∘ placement R c)) D :=
    fun _ hy => gammaWithin G hS hR c hy k i j
  rw [fderivWithin_congr he (he hz),fderivWithin_const_smul_field _ hu,
    derivativeWithin H hS hR c hz,← mul_smul,← sq]
  rfl

theorem curvatureWithin (k j a b : Fin 4) :
    Einstein.curvatureWithin (domain (S / lengthScale R) univ) (G ∘ placement R c) z k j a b =
      lengthScale R ^ 2 * Einstein.curvatureWithin (domain S univ) G (placement R c z) k j a b := by
  have hprod (u v : ℝ) :
      lengthScale R * u * (lengthScale R * v) = lengthScale R ^ 2 * (u * v) := by ring
  simp only [Einstein.curvatureWithin,gamma_derivative G hS hR c hz,gammaWithin G hS hR c hz,
    hprod,← Finset.mul_sum,mul_add,mul_sub]

theorem ricciWithin (i j : Fin 4) :
    Einstein.ricciWithin (domain (S / lengthScale R) univ) (G ∘ placement R c) z i j =
      lengthScale R ^ 2 * Einstein.ricciWithin (domain S univ) G (placement R c z) i j := by
  rw [Einstein.ricciWithin,Einstein.ricciWithin,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => curvatureWithin G hS hR c hz k j k i

end Curvature.Exterior.Rescale
