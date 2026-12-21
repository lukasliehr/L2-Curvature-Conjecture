import Curvature.Parabolic.GraphSetting.Data
import Curvature.Parabolic.GraphSetting.Time

/-!
# Data, graph fields and the phase

Definition `st:parabolic:graph-setting`. The pointwise formulas
are independent of any exterior or time-interval assumption.
The Euclidean data condition controls the global Cartesian norms
and identifies the coordinate formula with the metric connection.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat grad Γ)
open Sobolev (axis indices MultiIndex directional coordinateDirections sum_coord_axis)

theorem entry_zero (g k : Field) (x : Ambient) :
    entry g k 0 x = ‖g x - 1‖ + ‖k x‖ := by rw [entry,Mixed.derivs_zero,Mixed.derivs_zero]

private theorem derivative_sub_one (g : Field) (v : Ambient) (vs : List Ambient) :
    directional (v :: vs) (fun x => g x - 1) = directional (v :: vs) g := by
  induction vs generalizing v with
  | nil =>
    funext x
    exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (x := x) (f := g) 1) v
  | cons w vs ih =>
    rw [directional,ih w]
    rfl

theorem entry_nonzero (g k : Field) {m : MultiIndex 3} (hm : m ≠ 0) (x : Ambient) :
    entry g k m x = ‖Mixed.derivs axis m g x‖ + ‖Mixed.derivs axis m k x‖ := by
  have hn : coordinateDirections m ≠ [] := by
    intro he
    have hh := Sobolev.coordinateDirections_length m
    rw [he,List.length_nil] at hh
    apply hm
    exact funext fun i => Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (f := m) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hh.ge)
  obtain ⟨v,l,he⟩ := List.exists_cons_of_ne_nil hn
  simp only [entry,Mixed.derivs_axis,he,derivative_sub_one]

theorem size_mono (g k : Field) : Monotone (fun n => size n g k) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hm => Sobolev.mem_indices.mpr ((Sobolev.mem_indices.mp hm).trans h))
    (fun m _ _ => Real.iSup_nonneg (entry_nonneg g k m))

theorem Data.deviation_size {R : ℝ} {g k : Field} (h : Data R g k) (n : ℕ) :
    deviation g ≤ size n g k :=
  (ciSup_le h.op_le).trans (size_mono g k (Nat.zero_le n))

theorem connection_eq_christoffel {g : Field} {U : Set Ambient} {x : Ambient}
    (hg : RicciCoordinates.Metric₂ g U) (hs : ContDiffOn ℝ ∞ g U) (hx : x ∈ U)
    (u v : Ambient) : connection (g x) (grad g x) u v =
      Chart.christoffel (RicciCoordinates.field g) x u v := by
  let L := Chart.christoffel (RicciCoordinates.field g) x
  have he (a : Fin 3) : L u v a = ∑ i, ∑ j, u i * (v j * L (axis i) (axis j) a) := by
    calc
      _ = L (∑ i, u i • axis i) (∑ j, v j • axis j) a := by rw [sum_coord_axis,sum_coord_axis]
      _ = _ := by
        change (EuclideanSpace.proj a : Ambient →L[ℝ] ℝ) (L (∑ i, u i • axis i) (∑ j, v j • axis j)) = _
        simp only [map_sum,map_smul,sum_apply,smul_apply,
          smul_eq_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact mul_left_comm _ _ _
  apply PiLp.ext
  intro a
  change connection _ _ u v a = L u v a
  rw [connection_coordinates,he]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hΓ : Γ g a i j x = L (axis i) (axis j) a := RicciCoordinates.Γ_chart hg hs hx a i j
  rw [hΓ]
  ring

end Curvature.Parabolic.Graph
