import Curvature.Optical.ScreenAlgebra
import Curvature.Geometry.Optical.Screen

/-!
# Completing a prescribed orthonormal screen basis

Keep the screen axes in the order specified by the caller. In
particular, the identification does not depend on choosing a new
orientation at a cap.
-/

open Module
noncomputable section

namespace Curvature.Optical.Contraction

open Bel.Null (axis Index)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Screen V} {e : Basis Index ℝ s.plane}

def tuple (s : Screen V) (e : Basis Index ℝ s.plane) : Slot → V :=
  ![s.T,(e 0).val,(e 1).val,s.N]

theorem gram (hs : s.Valid) (he : Observer.OrthoFrame s.gamma e) (i j : Slot) :
    s.flat (tuple s e i) (tuple s e j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  have ht (i : Index) := (s.mem.mp (e i).property).1
  have hn (i : Index) := (s.mem.mp (e i).property).2
  have ht' (i : Index) := (hs.symm _ _).trans (ht i)
  have hn' (i : Index) := (hs.symm _ _).trans (hn i)
  have h (i j : Index) : s.flat (e i) (e j) = if i = j then 1 else 0 := he i j
  fin_cases i <;> fin_cases j
  · exact hs.time
  · exact ht 0
  · exact ht 1
  · exact hs.orthogonal
  · exact ht' 0
  · exact h 0 0
  · exact h 0 1
  · exact hn' 0
  · exact ht' 1
  · exact h 1 0
  · exact h 1 1
  · exact hn' 1
  · exact hs.orthogonal'
  · exact hn 0
  · exact hn 1
  · exact hs.unit

theorem adapted (hs : s.Valid) (he : Observer.OrthoFrame s.gamma e)
    (hd : finrank ℝ V = 4) :
    ∃ b : Basis Slot ℝ V, Observer.LorentzFrame s.flat.toLinearMap b 0 ∧
      b 0 = s.T ∧ b 3 = s.N ∧ ∀ i, axis b i = (e i).val := by
  have hi : LinearIndependent ℝ (tuple s e) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have h := congrArg (s.flat (tuple s e i)) ha
    simp only [map_sum,map_smul,smul_eq_mul,gram hs he,mul_ite,mul_zero,
      Fintype.sum_ite_eq,map_zero] at h
    split_ifs at h <;> simpa using h
  have hc : Fintype.card Slot = finrank ℝ V := by simp [Slot,hd]
  let b := basisOfLinearIndependentOfCardEqFinrank hi hc
  have hb : ⇑b = tuple s e := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b,?_,congrFun hb 0,congrFun hb 3,?_⟩
  · intro i j
    rw [hb]
    exact gram hs he i j
  · intro i
    rw [axis,hb]
    fin_cases i <;> rfl

end Curvature.Optical.Contraction
