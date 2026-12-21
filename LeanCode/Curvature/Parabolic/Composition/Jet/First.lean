import Curvature.Parabolic.Fourier.Components
import Curvature.Parabolic.Fourier.Constants
import Curvature.Parabolic.Composition.Jet.Scalar

/-!
# The scalar first jet as a Sobolev isometry

For Lemma 20.9 (`sc:parabolic:composition`), use the same
coordinate order as the coefficient functions. The first entry
is the undifferentiated height and the last two are its gradient.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def jetSlot (s : ℝ) : Fin 3 → H (s+1) →L[ℝ] H s :=
  Fin.cons (realLower (by linarith : s ≤ s+1) 2 ℝ) (D1 s)

def jetMap (s : ℝ) : H (s+1) →L[ℝ] Hs.realSpace s 2 (Domain 3) :=
  (assemble s 2 (Fin 3)).comp (ContinuousLinearMap.pi (jetSlot s))

theorem jetMap_norm (s : ℝ) (u : H (s+1)) : ‖jetMap s u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [jetMap,ContinuousLinearMap.comp_apply,assemble_norm_sq,Fin.sum_univ_succ]
  simp only [ContinuousLinearMap.pi_apply,jetSlot,Fin.cons_zero,Fin.cons_succ]
  exact D1_sum s u

def jet (s : ℝ) : H (s+1) →ₗᵢ[ℝ] Hs.realSpace s 2 (Domain 3) :=
  ⟨(jetMap s).toLinearMap,jetMap_norm s⟩

theorem jet_norm (s : ℝ) (u : H (s+1)) : ‖jet s u‖ = ‖u‖ := (jet s).norm_map _

variable {s t : ℝ}

theorem jet_slot (s : ℝ) (u : H (s+1)) (i : Fin 3) :
    disassemble s 2 (Fin 3) (jet s u) i = jetSlot s i u :=
  congrFun (disassemble_assemble s 2 (Fin 3) (fun j => jetSlot s j u)) i

theorem jet_lower (h : s ≤ t) (u : H (t+1)) :
    realLower h 2 (Domain 3) (jet t u) =
      jet s (realLower (add_le_add h (le_refl 1)) 2 ℝ u) := by
  apply disassemble_injective s 2 (Fin 3)
  funext i
  rw [disassemble_lower,jet_slot,jet_slot]
  cases i using Fin.cases with
  | zero =>
    simp only [jetSlot,Fin.cons_zero]
    rw [realLower_trans,realLower_trans]
  | succ i =>
    simp only [jetSlot,Fin.cons_succ]
    exact D1_lower h i u

theorem jet_value (hs : 1 < s) (u : H (s+1)) (x : Domain 2) :
    Hs.realRepresentative (jet s u) x 0 = Hs.realRepresentative u x ∧
    ∀ i : Fin 2, Hs.realRepresentative (jet s u) x i.succ =
      fderiv ℝ (Hs.realRepresentative u) x (axis i) := by
  have hh : ((2:ℕ):ℝ)/2 < s := by norm_num; assumption
  constructor
  · rw [← disassemble_value hh (Fin 3),jet_slot,jetSlot,Fin.cons_zero,realLower_value hh]
  · intro i
    rw [← disassemble_value hh (Fin 3),jet_slot,jetSlot,Fin.cons_succ,D1_value hs]

theorem realLower_norm_eq {s t r : ℝ} (hs : s ≤ r) (ht : t ≤ r) (he : s = t) (u : H r) :
    ‖realLower hs 2 ℝ u‖ = ‖realLower ht 2 ℝ u‖ := by
  subst s
  rfl

theorem jet_sup (hs : 2 ≤ s) (u : H (s+1)) (x : Domain 2) :
    ‖Hs.realRepresentative (jet s u) x‖ ≤
      CS * ‖realLower (by linarith : 3 ≤ s+1) 2 ℝ u‖ := by
  have hh := CS_bound (realLower hs 2 (Domain 3) (jet s u)) x
  rw [realLower_value (by norm_num) hs,jet_lower hs,jet_norm] at hh
  refine hh.trans_eq (congrArg (CS * ·) (realLower_norm_eq _ _ (by norm_num) u))

end Curvature.Parabolic
