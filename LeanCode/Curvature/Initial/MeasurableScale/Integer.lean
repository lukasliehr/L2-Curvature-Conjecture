import Curvature.Initial.MeasurableScale.Classes

/-!
# Continuity at any one integer order

Both Fourier spaces in `st:fm061-1:measurable-scale` have the same
characterization by weak Cartesian derivatives and the same upper
bound by the finite family of derivative norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.MeasurableScale
open Parabolic.Graph (Label Plane)
open Continuity (times box)
open Sobolev (L2Class MultiIndex indices HasWeakPartial HasL2Partials)

structure Model (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) where
  phys : V →L[ℝ] L2Class 2 E
  injective : Function.Injective phys
  contains : ∀ u, HasL2Partials m u → u ∈ range phys
  bound : ∀ (u : V) (v : MultiIndex 2 → L2Class 2 E),
    (∀ α ∈ indices 2 m, HasWeakPartial ⊤ α (phys u) (v α)) →
    ‖u‖^2 ≤ 3^m * ∑ α ∈ indices 2 m, ‖v α‖^2

namespace Model
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (M : Model E V m) {r t s : ℝ} {p : Label → E} (h : Data r p)

theorem range_slice (l : Word) (ht : t ∈ times r) :
    h.sliceClass l t ∈ range M.phys :=
  M.contains _ (fun α _ => ⟨_,h.weak l ht α⟩)

def path (l : Word) (t : ℝ) : V :=
  if ht : t ∈ times r then (M.range_slice h l ht).choose else 0

theorem path_eq (l : Word) (ht : t ∈ times r) :
    M.phys (M.path h l t) = h.sliceClass l t := by
  rw [path,dif_pos ht]
  exact (M.range_slice h l ht).choose_spec

theorem represents (l : Word) (ht : t ∈ times r) :
    ⇑(M.phys (M.path h l t)) =ᵐ[volume] fun y => jet r p l (t,y) := by
  rw [M.path_eq h l ht]
  exact h.sliceClass_ae l ht

theorem difference (l : Word) (ht : t ∈ times r) (hs : s ∈ times r) :
    ‖M.path h l t - M.path h l s‖^2 ≤ (3:ℝ)^m *
      ∑ α ∈ indices 2 m, ‖h.sliceClass (spatial α l) t - h.sliceClass (spatial α l) s‖^2 := by
  refine M.bound _ (fun α => h.sliceClass (spatial α l) t - h.sliceClass (spatial α l) s)
    (fun α _ => ?_)
  rw [map_sub,M.path_eq h l ht,M.path_eq h l hs]
  exact h.weak_difference l ht hs α

theorem continuous (l : Word) : ContinuousOn (M.path h l) (times r) := by
  choose B hB using fun α => h.slice_lipschitz (spatial α l)
  let D := (3:ℝ)^m * ∑ α ∈ indices 2 m, B α ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨√D,Real.sqrt_nonneg _⟩) ?_).continuousOn
  intro t ht s hs
  rw [dist_eq_norm,dist_eq_norm]
  change ‖M.path h l t - M.path h l s‖ ≤ √D * ‖t - s‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hD]
  refine (M.difference h l ht hs).trans ?_
  unfold D
  rw [mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (by positivity)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB α t ht s hs) 2

end Model
end Curvature.Initial.MeasurableScale
