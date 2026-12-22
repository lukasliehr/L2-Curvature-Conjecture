import Curvature.Exterior.Velocity.Christoffel
import Curvature.Exterior.Velocity.Length
import Curvature.Geometry.Contraction
import Curvature.Initial.Continuity.Frame

/-!
# Physical observer frames in a comparison chart

For `st:fd094-1:curvature`, the ordered sum in the physical frame
computes the full observer contraction. Each of these same vectors
has target observer length one after applying the comparison map.
-/

open Module Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.CurvatureModel

open Einstein (X SpatialVector point)
open Einstein.BottomConstraints (ambient_spatial coefficients normal_orthogonal)
open Initial.Continuity (frame)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {x z : X}

private theorem symmetric (f : Fields) (x v w : X) :
    f.spacetime x v w = f.spacetime x w v :=
  RicciCoordinates.form_symm (Einstein.symm (coefficients f.n f.g x)) v w

theorem observer_form (f : Fields) (x v w : X) :
    Observer.form (f.spacetime x).toBilinForm (f.T x) v w = f.observer x v w := by
  rw [Observer.form_apply,Fields.observer]
  simp only [ContinuousLinearMap.toBilinForm_apply,symmetric f x v (f.T x),
    symmetric f x w (f.T x)]

theorem frame_gram (hd : Input p η f) (hx : x ∈ f.D) (i k : Fin 4) :
    f.spacetime x (f.observerFrame x i) (f.observerFrame x k) =
      if i = k then (if i = 0 then -1 else 1) else 0 := by
  cases i using Fin.cases <;> cases k using Fin.cases
  · exact Einstein.BottomConstraints.normal_unit f.g (hd.geometry.positive _ hx)
  · rename_i k
    rw [if_neg (Ne.symm (Fin.succ_ne_zero k))]
    exact normal_orthogonal _ _ _ _
  · rename_i i
    rw [if_neg (Fin.succ_ne_zero i),symmetric]
    exact normal_orthogonal _ _ _ _
  · rename_i i k
    simp only [Fields.observerFrame,Fin.cases_succ,Fields.spacetime,ambient_spatial,frame,
      Initial.Continuity.frame_pairing (hd.geometry.definite _ hx),Fin.succ_inj,
      Fin.succ_ne_zero,if_false]
    simp [Sobolev.axis,EuclideanSpace.inner_single_right,eq_comm]

/-- In physical coordinates the frame is a basis with the time
vector first, orthonormal for the positive observer form. -/
theorem physical_frame (hd : Input p η f) (hx : x ∈ f.D) :
    ∃ b : Basis (Fin 4) ℝ X, ⇑b = f.observerFrame x ∧
      Observer.LorentzFrame (f.spacetime x).toBilinForm b 0 ∧
      Observer.OrthoFrame (Observer.form (f.spacetime x).toBilinForm (f.T x)) b := by
  have hi : LinearIndependent ℝ (f.observerFrame x) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have h := congrArg (f.spacetime x (f.observerFrame x i)) ha
    simp only [map_sum,map_smul,smul_eq_mul,frame_gram hd hx,mul_ite,mul_zero,
      Fintype.sum_ite_eq,map_zero] at h
    split_ifs at h <;> simpa using h
  let b := basisOfLinearIndependentOfCardEqFinrank hi finrank_euclideanSpace.symm
  have hb : ⇑b = f.observerFrame x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hl : Observer.LorentzFrame (f.spacetime x).toBilinForm b 0 := by
    intro i k
    rw [hb]
    exact frame_gram hd hx i k
  have h₀ : b 0 = f.T x := congrFun hb 0
  exact ⟨b,hb,hl,by rw [← h₀]; exact hl.ortho⟩

/-- The observer length of a covariant array agrees with the inverse
metric contraction in any coordinate basis. -/
theorem observer_length (hd : Input p η f) (hx : x ∈ f.D) {r : ℕ}
    (A : X [×r]→L[ℝ] ℝ) (b : Basis (Fin 4) ℝ X) :
    f.observerLength x A = Real.sqrt (Observer.contract
      (Observer.form (f.spacetime x).toBilinForm (f.T x)) b A.toMultilinearMap A.toMultilinearMap) := by
  obtain ⟨e,he,_,ho⟩ := physical_frame hd hx
  rw [ho.contract_eq_sq,he]
  rfl

variable (d : Comparison p η f j c τ M C)
include d

theorem frame_basis (hz : z ∈ source f j) :
    let x := placement (radius j) c z
    ∃ b : Basis (Fin 4) ℝ X, ⇑b = f.observerFrame x ∧
      Observer.OrthoFrame (Observer.form (f.spacetime x).toBilinForm (f.T x)) b := by
  obtain ⟨b,hb,_,ho⟩ := physical_frame d.input (Comparison.physical (c := c) hz)
  exact ⟨b,hb,ho⟩

theorem frame_pairing (hz : z ∈ source f j) (i k : Fin 4) :
    let x := placement (radius j) c z
    f.observer x (f.observerFrame x i) (f.observerFrame x k) = if i = k then 1 else 0 := by
  obtain ⟨b,hb,ho⟩ := frame_basis d hz
  dsimp only
  rw [← observer_form,← hb]
  exact ho i k

theorem pushed_unit (hz : z ∈ source f j) (i : Fin 4) :
    d.observerLength z (fderivWithin ℝ d.F (source f j) z
      (f.observerFrame (placement (radius j) c z) i)) = 1 := by
  rw [Comparison.observerLength,Velocity.length,d.observer_pullback hz]
  change Real.sqrt (f.observer (placement (radius j) c z) _ _) = 1
  rw [frame_pairing d hz i i,if_pos rfl,Real.sqrt_one]

theorem push_frame (hs : C 0 * f.amplitude j ≤ 1/8) (hz : z ∈ source f j) (i : Fin 4) :
    ‖fderivWithin ℝ d.F (source f j) z (f.observerFrame (placement (radius j) c z) i)‖ ≤
      Velocity.factor M := by
  have hm := (d.metric_bound (d.map.maps hz)).trans (hs.trans (by norm_num : (1:ℝ)/8 ≤ 1/2))
  exact (d.observer_comparison hz hm _).1.trans_eq (by rw [pushed_unit d hz i,mul_one])

end Curvature.Exterior.CurvatureModel
