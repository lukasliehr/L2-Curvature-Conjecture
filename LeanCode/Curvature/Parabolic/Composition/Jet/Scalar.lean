import Curvature.Parabolic.Fourier.Partial
import Curvature.Weighted.Products.Basic

/-!
# Exact first-order decomposition on the plane

For `sc:parabolic:composition` and `sc:parabolic:principal-product`,
sum all the spatial symbols before bounding any one of them.
The order can be any real number.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


open Mixed (unitIndex)
open Sobolev (HasWeakDeriv)

theorem axis_directions (i : Fin 2) : Sobolev.coordinateDirections (unitIndex i) = [axis i] :=
  List.perm_singleton.mp (Sobolev.single_coordinate_perm i).symm

def D1 (s : ℝ) (i : Fin 2) : H (s+1) →L[ℝ] H s :=
  realPartialOf s (s+1) (unitIndex i) ℝ (by simp [unitIndex])

variable {s t : ℝ}

theorem D1_frequency (i : Fin 2) (u : H (s+1)) :
    (D1 s i u).val.frequency =ᵐ[volume] fun ξ =>
      (2 * π * Complex.I) • (ξ i • u.val.frequency ξ) := by
  refine (realPartialOf_frequency (unitIndex i) (by simp [unitIndex]) u).trans
    (.of_forall fun ξ => ?_)
  rw [Hs.derivativeFrequency,← Sobolev.symbol_coordinates,axis_directions]
  simp only [Sobolev.symbol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    axis,EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul,mul_smul,Complex.coe_smul]

theorem D1_weak (hs : 0 ≤ s) (i : Fin 2) (u : H (s+1)) :
    HasWeakDeriv volume ⊤ [axis i] (Hs.realPhysical (by linarith : 0 ≤ s+1) u)
      (Hs.realPhysical hs (D1 s i u)) := by
  have hh := realPartialOf_weak hs (unitIndex i) (by simp [unitIndex]) (by linarith) u
  rw [Sobolev.HasWeakPartial,axis_directions] at hh
  exact hh

theorem D1_value (hs : 1 < s) (i : Fin 2) (u : H (s+1)) (x : Domain 2) :
    Hs.realRepresentative (D1 s i u) x = fderiv ℝ (Hs.realRepresentative u) x (axis i) := by
  rw [D1,realPartialOf_value (by norm_num; assumption),axis_directions]
  rfl

theorem D1_bound (s : ℝ) (i : Fin 2) (u : H (s+1)) : ‖D1 s i u‖ ≤ ‖u‖ :=
  realPartialOf_bound _ _ u

theorem D1_lower (h : s ≤ t) (i : Fin 2) (u : H (t+1)) :
    realLower h 2 ℝ (D1 t i u) =
      D1 s i (realLower (add_le_add h (le_refl 1)) 2 ℝ u) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine ((realLower_frequency h _).trans (D1_frequency i u)).trans
    (EventuallyEq.trans ?_ (D1_frequency i _).symm)
  filter_upwards [realLower_frequency (add_le_add h (le_refl 1)) u] with ξ hξ
  rw [hξ]

theorem D1_sum (s : ℝ) (u : H (s+1)) :
    ‖realLower (by linarith : s ≤ s+1) 2 ℝ u‖^2 + (∑ i, ‖D1 s i u‖^2) = ‖u‖^2 := by
  let L := realLower (by linarith : s ≤ s+1) 2 ℝ u
  change ‖L.val‖^2 + (∑ i, ‖(D1 s i u).val‖^2) = ‖u.val‖^2
  simp_rw [Hs.norm_sq_eq_integral]
  have hi (i : Fin 2) (_ : i ∈ Finset.univ) := Hs.integrable_weighted_sq (D1 s i u).val
  rw [← integral_finsetSum _ hi,← integral_add (Hs.integrable_weighted_sq L.val)
    (integrable_finsetSum _ hi)]
  refine integral_congr_ae ?_
  filter_upwards [realLower_frequency (by linarith : s ≤ s+1) u,ae_all_iff.mpr
    (fun i => D1_frequency i u)] with ξ hξ hd
  change L.val.frequency ξ = u.val.frequency ξ at hξ
  simp only [hξ,hd,← Finset.mul_sum,← mul_add,← Sobolev.first_order_weight_sq]
  rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le,mul_pow,← mul_assoc,← Real.rpow_two,
    ← Real.rpow_add (weight_pos _)]
  ring_nf

theorem D1_sum_le (s : ℝ) (u : H (s+1)) : (∑ i, ‖D1 s i u‖^2) ≤ ‖u‖^2 :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (D1_sum s u)

end Curvature.Parabolic
