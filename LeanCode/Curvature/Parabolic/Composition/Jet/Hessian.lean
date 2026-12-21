import Curvature.Parabolic.Composition.Jet.First
import Curvature.Geometry.Background.Calculus

/-!
# The ordered two-by-two Hessian

The first-order sum-of-squares identity is applied twice before
any component is discarded. This gives operator norm at most one
for the full Hessian, including both mixed entries.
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

def D2Of (h : s+2 ≤ t) : H t →L[ℝ] Hs.realSpace s 2 Mat :=
  (assemble s 2 (Fin 2 × Fin 2)).comp (ContinuousLinearMap.pi fun ij =>
    D1 s ij.1 ∘L D1 (s+1) ij.2 ∘L realLower (by linarith : s+1+1 ≤ t) 2 ℝ)

def D2 (s : ℝ) : H (s+2) →L[ℝ] Hs.realSpace s 2 Mat := D2Of le_rfl

theorem D2Of_entry (h : s+2 ≤ t) (u : H t) (i j : Fin 2) :
    disassemble s 2 (Fin 2 × Fin 2) (D2Of h u) (i,j) =
      D1 s i (D1 (s+1) j (realLower (by linarith : s+1+1 ≤ t) 2 ℝ u)) := by
  rw [D2Of,ContinuousLinearMap.comp_apply,disassemble_assemble]
  rfl

theorem D2Of_bound (h : s+2 ≤ t) (u : H t) :
    ‖D2Of h u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [disassemble_norm_sq s 2 (Fin 2 × Fin 2),Fintype.sum_prod_type,Finset.sum_comm]
  let w := realLower (by linarith : s+1+1 ≤ t) 2 ℝ u
  refine le_trans ?_ ((D1_sum_le (s+1) w).trans
    (pow_le_pow_left₀ (norm_nonneg _) (realLower_norm _ u) 2))
  refine Finset.sum_le_sum fun j _ => ?_
  simp_rw [D2Of_entry h]
  exact D1_sum_le s (D1 (s+1) j w)

theorem D2Of_norm (h : s+2 ≤ t) : ‖D2Of h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (D2Of_bound h u).trans_eq (one_mul _).symm

theorem D2_norm (s : ℝ) : ‖D2 s‖ ≤ 1 := D2Of_norm le_rfl

theorem D2_bound (s : ℝ) (u : H (s+2)) : ‖D2 s u‖ ≤ ‖u‖ := D2Of_bound le_rfl u

theorem D2Of_value (hs : 1 < s) (h : s+2 ≤ t) (u : H t) (x : Domain 2) (i j : Fin 2) :
    Hs.realRepresentative (D2Of h u) x (i,j) =
      fderiv ℝ (fderiv ℝ (Hs.realRepresentative u)) x (axis i) (axis j) := by
  have he : ((2:ℕ):ℝ)/2 < s := by norm_num; assumption
  let w := realLower (by linarith : s+1+1 ≤ t) 2 ℝ u
  have hh : Hs.realRepresentative (D1 (s+1) j w) =
      fun x => fderiv ℝ (Hs.realRepresentative u) x (axis j) := by
    funext y
    rw [D1_value (by linarith : 1 < s+1),show Hs.realRepresentative w =
      Hs.realRepresentative u from realLower_value (by linarith) _ u]
  rw [← disassemble_value he (Fin 2 × Fin 2),D2Of_entry h,D1_value hs,hh]
  have hc := Hs.realRepresentative_contDiff (k := 2) (by norm_num; linarith) u
  exact (GeometryBackground.mixed_second (by simpa using hc.contDiffAt (x := x))
    (axis i) (axis j)).1

theorem D2_value (hs : 1 < s) (u : H (s+2)) (x : Domain 2) (i j : Fin 2) :
    Hs.realRepresentative (D2 s u) x (i,j) =
      fderiv ℝ (fderiv ℝ (Hs.realRepresentative u)) x (axis i) (axis j) :=
  D2Of_value hs le_rfl u x i j

theorem D2Of_lower {r v : ℝ} (hr : r ≤ s) (hv : v ≤ t)
    (h : s+2 ≤ t) (h' : r+2 ≤ v) (u : H t) :
    realLower hr 2 Mat (D2Of h u) = D2Of h' (realLower hv 2 ℝ u) := by
  apply disassemble_injective r 2 (Fin 2 × Fin 2)
  funext ij
  obtain ⟨i,j⟩ := ij
  rw [disassemble_lower,D2Of_entry,D2Of_entry,D1_lower,D1_lower,realLower_trans,realLower_trans]

theorem D2_lower (h : s ≤ t) (u : H (t+2)) :
    realLower h 2 Mat (D2 t u) = D2 s (realLower (add_le_add h (le_refl 2)) 2 ℝ u) :=
  D2Of_lower h _ le_rfl le_rfl u

theorem D2Of_entry_weak (hs : 0 ≤ s) (h : s+2 ≤ t) (u : H t) (i j : Fin 2) :
    Sobolev.HasWeakDeriv volume ⊤ [axis j,axis i] (Hs.realPhysical (by linarith : 0 ≤ t) u)
      (Hs.realPhysical hs (disassemble s 2 (Fin 2 × Fin 2) (D2Of h u) (i,j))) := by
  have he (r : ℝ) (hr : 0 ≤ r) (ht : r ≤ t) :
      Hs.realPhysical hr (realLower ht 2 ℝ u) = Hs.realPhysical (hr.trans ht) u := by
    apply Sobolev.embedL2_injective
    rw [Hs.embedL2_realPhysical,Hs.embedL2_realPhysical]
    change Hs.physical hr (Hs.lower ht u.val) = _
    simp only [Hs.physical,ContinuousLinearMap.comp_apply,Hs.lower_trans]
  rw [D2Of_entry,← he (s+1+1) (by linarith) (by linarith)]
  exact (D1_weak (by linarith : 0 ≤ s+1) j _).append (D1_weak hs i _)

end Curvature.Parabolic
