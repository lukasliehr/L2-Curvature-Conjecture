import Curvature.Registration.Prefix.JetEnergy.Variation
import Curvature.ScalarRegion.ConnectionProducts.Divergence

/-!
# Quadratic connection terms in the actual frame

Part 19, `jet:energy`, Step 3. Use the acceleration entries in
the temporal matrix and the spatial Coulomb divergence estimate.
The same full coefficient length includes both temporal factors.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration.UnitSlab

open Tensor (Entries curvatureAction)
open Connection (Mat squares)
open ScalarRegion.ConnectionProducts

private theorem entry_le (A : Mat) (i j : Slot) : ‖A i j‖ ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Real.norm_eq_abs,sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun k => A i k ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, A l k ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ _))

private theorem sum_three {V : Type*} [NormedAddCommGroup V] {f : Spatial → V} {c : ℝ}
    (h : ∀ i, ‖f i‖ ≤ c) : ‖∑ i, f i‖ ≤ 3*c := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_)
  simp [Spatial]

variable (R : UnitSlab true) (p : R.M) {j n : ℕ}

theorem acceleration_le (i : Spatial) : ‖R.C.a i p‖ ≤ R.arrayLength R.C.A p := by
  rw [← (R.C.temporal_boost i p).1]
  exact (entry_le _ _ _).trans (R.connection_one p 0)

theorem divergence_le : ‖R.C.S p‖ ≤ R.arrayLength R.C.A p * R.arrayLength R.C.A p := by
  have h := S_bound R.C p R.cartan.coulomb (R.C.vacuum_momentum R.cartan.vacuum)
  have he : ‖R.C.S p‖ = √(squares (R.C.S p)) := by
    rw [← Real.sqrt_sq (norm_nonneg _),frobenius_norm_sq]
    rfl
  have hs : 0 ≤ ∑ a, ‖R.C.A a p‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ spatialSquare R.C p := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [he,← R.connection_norm,← sq,Real.sq_sqrt hs,Fin.sum_univ_succ]
  refine h.trans ((div_le_self ht (by norm_num : (1:ℝ) ≤ 2)).trans
    (le_add_of_nonneg_of_le (sq_nonneg _) ?_))
  simp only [spatialSquare,squares,frobenius_norm_sq,le_refl]

theorem Pi_le : ‖R.C.Pi p‖ ≤ 4 * (R.arrayLength R.C.A p * R.arrayLength R.C.A p) := by
  let a := R.arrayLength R.C.A p
  have h : ‖∑ i : Spatial, R.C.a i p • R.C.A i.succ p‖ ≤ 3 * (a*a) := by
    refine sum_three fun i => ?_
    rw [norm_smul]
    exact mul_le_mul (R.acceleration_le p i) (R.connection_one p i.succ) (norm_nonneg _)
      (Real.sqrt_nonneg _)
  rw [Connection.Setting.Pi]
  exact (norm_add_le _ _).trans ((add_le_add h (R.divergence_le p)).trans_eq
    (by unfold a; ring))

theorem slot_le (hn : n ≤ 4+j) (U : Mat) (Z : Entries Slot 0 n) :
    ‖curvatureAction U Z‖ ≤ ((4+j : ℕ) : ℝ) * ‖U‖ * ‖Z‖ := by
  refine (action_norm U Z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
  exact Nat.cast_le.mpr (by omega)

theorem twice_le (hn : n ≤ 4+j) (Z : Entries Slot 0 n) (i : Slot) :
    ‖curvatureAction (R.C.A i p) (curvatureAction (R.C.A i p) Z)‖ ≤
      ((4+j : ℕ) : ℝ)^2 * ((R.arrayLength R.C.A p * R.arrayLength R.C.A p) * ‖Z‖) := by
  let d := ((4+j : ℕ) : ℝ)
  let a := R.arrayLength R.C.A p
  have hd : 0 ≤ d := by unfold d; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have h (W : Entries Slot 0 n) : ‖curvatureAction (R.C.A i p) W‖ ≤ d * a * ‖W‖ :=
    (slot_le hn _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (R.connection_one p i) hd) (norm_nonneg _))
  exact (h _).trans ((mul_le_mul_of_nonneg_left (h Z) (mul_nonneg hd ha)).trans_eq
    (by unfold d a; ring))

theorem quadratic_le (hn : n ≤ 4+j) (Z : Entries Slot 0 n) :
    ‖curvatureAction (R.C.Pi p) Z‖ +
      ‖∑ i : Spatial, curvatureAction (R.C.A i.succ p) (curvatureAction (R.C.A i.succ p) Z)‖ +
      ‖curvatureAction (R.C.A 0 p) (curvatureAction (R.C.A 0 p) Z)‖ ≤
      (4 * ((4+j : ℕ) : ℝ) + 4 * ((4+j : ℕ) : ℝ)^2) *
        ((R.arrayLength R.C.A p * R.arrayLength R.C.A p) * ‖Z‖) := by
  have h := (slot_le hn (R.C.Pi p) Z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (R.Pi_le p) (by positivity : 0 ≤ ((4+j : ℕ) : ℝ))) (norm_nonneg _))
  exact (add_le_add (add_le_add h (sum_three fun i => R.twice_le p hn Z i.succ))
    (R.twice_le p hn Z 0)).trans_eq (by ring)

end Curvature.Registration.UnitSlab
