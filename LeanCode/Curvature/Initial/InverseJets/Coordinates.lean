import Curvature.Calculus.Principal
import Curvature.Parabolic.Graph.Identities.Coordinates

/-!
# Coordinate words with at most two parameter slots

For `st:fd057-1:inverse-jets`, put the parameter first in the
height argument, matching the existing graph chart. The input
point is (x, λ). A nonzero coordinate in a parameter direction
costs one parameter slot in the multilinear expansion.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.InverseJets
open Parabolic.Graph (Plane Ambient)
open Sobolev (axis)

abbrev Source := Ambient × Plane
abbrev Target := Plane × ℝ × Plane
abbrev Letter := Fin 3 ⊕ Fin 2
abbrev Slot := Fin 2 ⊕ Unit ⊕ Fin 2

def direction : Letter → Source
  | .inl i => (axis i,0)
  | .inr j => (0,axis j)

def space : Slot → Target
  | .inl i => (axis i,0)
  | .inr (.inl _) => (0,1,0)
  | .inr (.inr j) => (0,0,axis j)

def coefficient (v : Target) : Slot → ℝ
  | .inl i => v.1 i
  | .inr (.inl _) => v.2.1
  | .inr (.inr j) => v.2.2 j

def param : Letter → ℕ
  | .inl _ => 0
  | .inr _ => 1

def marked : Slot → ℕ
  | .inl _ => 1
  | .inr _ => 0

def charged (v : Target) : ℕ := if v.1 = 0 then 0 else 1

variable {n : ℕ}

def weight (w : Fin n → Letter) : ℕ := ∑ i, param (w i)

def Restricted (A : Target [×n]→L[ℝ] ℝ) (M : ℝ) : Prop :=
  ∀ a : Fin n → Slot, (∑ i, marked (a i)) ≤ 2 → |A (space ∘ a)| ≤ M

theorem projection_le (v : Target) (i : Slot) : |coefficient v i| ≤ ‖v‖ := by
  rcases i with i|_|j
  · exact (PiLp.norm_apply_le v.1 i).trans (norm_fst_le v)
  · exact (norm_fst_le v.2).trans (norm_snd_le v)
  · exact (PiLp.norm_apply_le v.2.2 j).trans ((norm_snd_le v.2).trans (norm_snd_le v))

theorem split (v : Target) : ∑ i, coefficient v i • space i = v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply Prod.ext
  · simpa [coefficient,space] using Sobolev.sum_coord_axis v.1
  · apply Prod.ext
    · simp [coefficient,space]
    · simpa [coefficient,space] using Sobolev.sum_coord_axis v.2.2

theorem charge {v : Target} {i : Slot} (h : coefficient v i ≠ 0) : marked i ≤ charged v := by
  cases i with
  | inl i =>
    have hv : v.1 ≠ 0 := by
      intro he
      exact h (by simp [coefficient,he])
    simp [marked,charged,hv]
  | inr i => exact Nat.zero_le _

theorem expansion (A : Target [×n]→L[ℝ] ℝ) (v : Fin n → Target) :
    A v = ∑ a : Fin n → Slot, (∏ i, coefficient (v i) (a i)) • A (space ∘ a) := by
  calc
    _ = A.toMultilinearMap (fun i => ∑ j, coefficient (v i) j • space j) := by
      simp_rw [split]
      rfl
    _ = _ := by
      rw [A.toMultilinearMap.map_sum (fun (i : Fin n) (j : Slot) => coefficient (v i) j • space j)]
      exact Finset.sum_congr rfl fun a _ =>
        A.toMultilinearMap.map_smul_univ (fun i => coefficient (v i) (a i)) (space ∘ a)

def cost (n : ℕ) (B : ℝ) := (Fintype.card (Fin n → Slot) : ℝ) * B^n

theorem cost_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ cost n B := by unfold cost; positivity

theorem Restricted.bound {A : Target [×n]→L[ℝ] ℝ} {M B : ℝ} (hA : Restricted A M)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (v : Fin n → Target)
    (hv : ∀ i, ‖v i‖ ≤ B) (hw : (∑ i, charged (v i)) ≤ 2) :
    |A v| ≤ cost n B * M := by
  have hp (a : Fin n → Slot) :
      |(∏ i, coefficient (v i) (a i)) • A (space ∘ a)| ≤ B^n * M := by
    by_cases hz : ∏ i, coefficient (v i) (a i) = 0
    · rw [hz,zero_smul,abs_zero]
      positivity
    have hs : (∑ i, marked (a i)) ≤ 2 :=
      (Finset.sum_le_sum fun i hi => charge (Finset.prod_ne_zero_iff.mp hz i hi)).trans hw
    rw [smul_eq_mul,abs_mul,Finset.abs_prod]
    refine mul_le_mul ?_ (hA a hs) (abs_nonneg _) (by positivity)
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
      (fun i _ => (projection_le (v i) (a i)).trans (hv i))
  rw [expansion]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hp a).trans_eq
    (by simp [cost,mul_assoc]))

end Curvature.Initial.InverseJets
