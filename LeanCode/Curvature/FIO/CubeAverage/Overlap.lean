import Curvature.FIO.CubeAverage.Basic
import Curvature.Measure.Coarea.Integrals

/-!
# The volume of common centres

For `fio:cubes`, allow the intersection to be empty or have zero
volume. The error in the fraction of surviving centres is at most
the ℓ¹ length of the displacement divided by the side length.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.FIO.CubeAverage

def overlap (L : ℝ) (v : X) := ∏ i : Fin 3, max (1 - |v i| / L) 0

theorem overlap_nonneg (L : ℝ) (v : X) : 0 ≤ overlap L v :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

variable {L : ℝ} (hL : 0 < L)
include hL

theorem width (x y : ℝ) :
    max (min (x + L/2) (y + L/2) - max (x - L/2) (y - L/2)) 0 =
      L * max (1 - |x - y| / L) 0 := by
  rw [mul_max_of_nonneg _ _ hL.le,mul_zero,mul_sub,mul_one,mul_div_cancel₀ _ hL.ne']
  rcases le_total x y with h|h
  · rw [min_eq_left (by linarith),max_eq_right (show x - L/2 ≤ y - L/2 by linarith),
      abs_of_nonpos (by linarith : x - y ≤ 0)]
    ring_nf
  · rw [min_eq_right (by linarith),max_eq_left (show y - L/2 ≤ x - L/2 by linarith),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    ring_nf

theorem volume_inter (ξ ζ : X) :
    volume.real (cube L ξ ∩ cube L ζ) = L ^ 3 * overlap L (ξ - ζ) := by
  let a := fun i => max (ξ i - L/2) (ζ i - L/2)
  let b := fun i => min (ξ i + L/2) (ζ i + L/2)
  have he : cube L ξ ∩ cube L ζ = {x : X | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
    ext x
    simp only [cube,Volume.box,mem_inter_iff,mem_setOf_eq,a,b,max_le_iff,le_min_iff]
    grind
  rw [he,Measure.real,Coarea.box_volume,ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal',a,b,width hL,Finset.prod_mul_distrib]
  simp [overlap]

theorem overlap_le (v : X) : overlap L v ≤ 1 :=
  Finset.prod_le_one (fun _ _ => le_max_right _ _) fun i _ =>
    max_le (sub_le_self _ (by positivity)) zero_le_one

theorem deficit (v : X) :
    |overlap L v - 1| ≤ √3 / L * ‖v‖ := by
  let p := fun i : Fin 3 => max (1 - |v i| / L) 0
  have hp (s : Finset (Fin 3)) :
      1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, |v i| / L := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      have h₁ : ∏ j ∈ s, p j ≤ 1 :=
        Finset.prod_le_one (fun _ _ => le_max_right _ _) fun j _ =>
          max_le (sub_le_self _ (by positivity)) zero_le_one
      have h₂ : p i ≤ 1 := max_le (sub_le_self _ (by positivity)) zero_le_one
      have h₃ : 1 - |v i| / L ≤ p i := le_max_left _ _
      nlinarith only [ih,h₃,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
  have hs : ∑ i : Fin 3, |v i| ≤ √3 * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),EuclideanSpace.real_norm_sq_eq]
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin 3 => (1:ℝ)) (fun i => |v i|)
  rw [abs_of_nonpos (sub_nonpos.mpr (overlap_le hL v)),neg_sub]
  refine (hp Finset.univ).trans ?_
  rw [← Finset.sum_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hs hL.le

end Curvature.FIO.CubeAverage
