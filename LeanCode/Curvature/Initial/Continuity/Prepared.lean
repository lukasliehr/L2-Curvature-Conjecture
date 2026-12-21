import Curvature.Initial.Continuity.Data
import Curvature.Initial.Local.Data
import Curvature.Parabolic.Continuation.Threshold

/-!
# Low preparation of the incoming data

Definition 45.1(A1), `st:initial-cont:setting`. The pointwise
component bound is imposed only in the initial Cartesian coordinates.
The operator bound derived here passes to all orthogonal axes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic
open Parabolic.Graph (Field Ambient)
open Parabolic.Continuation (ε₀ ε₀_le)
open RicciCoordinates (Mat form)

structure Prepared (C ε : ℝ) (g k : Field) : Prop extends Graph.Data 1 g k where
  constant : 1 ≤ C
  positive_size : 0 < ε
  unit_size : ε ≤ 1
  threshold : 3*C*ε ≤ Continuation.Threshold.ε
  component : ∀ x : Ambient, ∀ i j, |(g x - 1) i j| ≤ C*ε
  ordered : orderedNorm g ≤ ENNReal.ofReal (C*ε)
  geometric : geometricNorm g k ≤ ENNReal.ofReal (C*ε)

theorem frobenius {G : Mat 3} {r : ℝ} (h : ∀ i j, |G i j| ≤ r) : ‖G‖ ≤ 3*r := by
  have hr := (abs_nonneg _).trans (h 0 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [frobenius_norm_sq]
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, r^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h i j) 2)
    _ = _ := by simp; ring

variable {C ε : ℝ} {g k : Field}

namespace Prepared
variable (h : Prepared C ε g k)
include h

theorem op_bound (x : Ambient) : ‖euclideanOperator (g x - 1)‖ ≤ 3*C*ε := by
  rw [mul_assoc]
  exact (opNorm_le_frobenius _).trans (frobenius (h.component x))

theorem deviation : Graph.deviation g ≤ 3*C*ε := ciSup_le h.op_bound

theorem local_data : Local.Prepared 1 g k :=
  ⟨h.toData,h.deviation.trans (h.threshold.trans (Continuation.Threshold.small.trans
    (min_le_left _ _)))⟩

theorem exterior_closed (x : Ambient) (hx : 1 ≤ ‖x‖) : g x = 1 ∧ k x = 0 :=
  h.local_data.exterior_closed x hx

theorem bounds (x v : Ambient) :
    (1/2:ℝ) * ‖v‖^2 ≤ form (g x) v v ∧ form (g x) v v ≤ 2 * ‖v‖^2 := by
  obtain ⟨hl,hu⟩ := h.local_data.bounds x v
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith [ε₀_le] : (1/2:ℝ) ≤ 1-ε₀)
    (sq_nonneg _)).trans hl, hu.trans (mul_le_mul_of_nonneg_right
      (by linarith [ε₀_le] : 1+ε₀ ≤ 2) (sq_nonneg _))⟩

theorem continuation : Continuation.Data 1 (1/2) 2 g k :=
  ⟨h.toData,by norm_num,by norm_num,h.bounds⟩

theorem bounded (m : Sobolev.MultiIndex 3) : ∃ B, ∀ x, Graph.entry g k m x ≤ B :=
  ⟨Graph.size (∑ i, m i) g k,fun _ => h.toData.entry_le (Sobolev.mem_indices.mpr le_rfl) _⟩

end Prepared
end Curvature.Initial.Continuity
