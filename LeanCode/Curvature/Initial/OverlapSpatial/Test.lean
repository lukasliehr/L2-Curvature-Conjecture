import Curvature.Initial.OverlapCylinder
import Curvature.Initial.SpatialRemainders
import Curvature.Parabolic.Interior.Mixed

/-!
# Interior tests on a hierarchy of smaller graph cylinders

Package the coefficient bounds at the graph, independently of the
center and of any requested derivative order. A single application of
the interior maximum estimate advances the spatial array by one order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.OverlapSpatial
open Parabolic.Interior (Event Q D Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open Parabolic.Graph (Field Ambient Label Plane)
open SpatialRemainders (Graph Coef Source MatrixCoef matrixLength entry length flag
  direction Y B P der Index)
open OverlapCylinder (ℓ ell_pos)
open Sobolev (directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {M K L η r R : ℝ} {Λ : ℕ → ℝ} {m n : ℕ}

def direct (i : Letter) := direction (.inl i)

structure Problem (M : ℝ) (Λ : ℕ → ℝ) where
  p : Graph
  A : MatrixCoef
  F : Coef
  z : Event
  η : ℝ
  size : η ∈ Ioc 0 1
  equation : p.Equation A F
  inside : Q z ℓ ⊆ p.Ω
  elliptic : ∀ x ∈ Q z ℓ, Elliptic (p.matrix A x)
  value : ∀ x ∈ Q z ℓ, |p.r x| ≤ M * η
  slope : ∀ x ∈ Q z ℓ, ‖D p.r x‖ ≤ M * η
  coefficients : ∀ x ∈ Q z ℓ, ∀ n : ℕ,
    (∀ i ≤ n, matrixLength A i (p.graph x) ≤ Λ n) ∧
    (∀ i ≤ n, length direction F i (p.graph x) ≤ Λ n) ∧
    (∀ i ≤ n, 0 < i → length Y F i (p.graph x) ≤ Λ n * η) ∧
    (∀ l : Word, l.length ≤ n → |directional (l.map direct) F (p.graph x)| ≤ Λ n * η)

def buffer (K L : ℝ) (m : ℕ) :=
  max K (max (Graph.driftCost K L) (SpatialRemainders.constant m K L))

namespace Problem
variable (h : Problem M Λ)

def Spatial (R : ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∀ x ∈ Q h.z R, ∀ i ≤ m, ‖h.p.array i x‖ ≤ K * h.η

theorem base : h.Spatial ℓ 1 M := by
  intro x hx i hi
  have he : ‖h.p.array 0 x‖ = |h.p.r x| := by
    rw [← Real.norm_eq_abs]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_subsingleton _ Fin.elim0]
    rfl
  interval_cases i
  · rw [he]; exact h.value _ hx
  have he' : ‖h.p.array 1 x‖ = ‖D h.p.r x‖ := by
    rw [h.p.array_succ 0 (h.inside hx)]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_subsingleton _ Fin.elim0,
      h.p.D_entry (h.inside hx),Parabolic.Interior.Mixed.first_eq h.p.opened h.p.smooth (h.inside hx)]
    rfl
  rw [he']
  exact h.slope _ hx

theorem test (hR : 0 < R) (hR' : R ≤ ℓ) (hm : 1 ≤ m)
    (hk : 1 ≤ K) (hl : 1 ≤ Λ (m+1)) (hsp : h.Spatial R m K) :
    Parabolic.Interior.Test h.z R (buffer K (Λ (m+1)) (m+1)) h.η (flag (m+1))
      (h.p.array m) (h.p.matrix h.A) (h.p.V h.A h.F) := by
  have hs := Parabolic.Interior.subset h.z hR.le hR'
  have ht (x) (hx : x ∈ Q h.z R) : h.p.Test h.A h.F x (m+1) K (Λ (m+1)) h.η := by
    obtain ⟨a,b,c,_⟩ := h.coefficients x (hs hx) (m+1)
    exact ⟨h.inside (hs hx),h.size,fun i hi => hsp x hx i (by omega),a,b,c⟩
  have ha : 2 ≤ m+1 := by omega
  have hc : SpatialRemainders.constant (m+1) K (Λ (m+1)) ≤ buffer K (Λ (m+1)) (m+1) :=
    (le_max_right ..).trans (le_max_right ..)
  have he := h.size.1
  refine ⟨he,h.size.2,SpatialRemainders.flag_eq _,
    ⟨h.p.Ω,h.p.opened,hs.trans h.inside,h.p.array_smooth _,h.equation.matrix_smooth,
      h.equation.V_smooth⟩,fun x hx => h.elliptic x (hs hx),?_,?_,?_,?_⟩
  · intro x hx
    refine ((ht x hx).drift_bound ha hk hl).trans ?_
    rw [h.p.array_succ _ (h.inside (hs hx))]
    refine mul_le_mul ((le_max_left ..).trans (le_max_right ..)) ?_
      (by split <;> positivity) (zero_le_one.trans (hk.trans (le_max_left ..)))
    split <;> simp
  · exact fun x hx => (hsp x hx m le_rfl).trans (mul_le_mul_of_nonneg_right (le_max_left ..) he.le)
  · exact fun x hx => ((ht x hx).interior h.equation ha hk hl).1.trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  · intro x hx
    have hf : 0 ≤ flag (m+1) := by unfold flag; split <;> norm_num
    exact ((ht x hx).interior h.equation ha hk hl).2.trans
      (mul_le_mul_of_nonneg_right hc (by positivity))

end Problem

end Curvature.Initial.OverlapSpatial
