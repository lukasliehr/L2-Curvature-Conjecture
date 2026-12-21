import Curvature.Registration.Prefix.Trace.Pointwise
import Curvature.Registration.Prefix.GraphSobolev.Basis

/-!
# Both derivatives in the graph input norm

For `jet:trace`, apply the same component bound to a normal vector
and to an orthonormal triple of graph tangents. Use the actual graph
map when differentiating the components in the three tangent slots.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace JetTrace

def count (j : ℕ) : ℝ := 4^(4+j)
def arrayCost (j : ℕ) := √(3*count j)
theorem count_pos (j : ℕ) : 0 < count j := by unfold count; positivity
theorem arrayCost_pos (j : ℕ) : 0 < arrayCost j :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (count_pos _))

theorem component_bound {q j : ℕ} (hj : q ≤ j) {B : ℝ}
    (f : (Fin (4+q) → Slot) → ℝ) (hf : ∀ i, |f i| ≤ B) :
    ∑ i, f i ^ 2 ≤ count j * B^2 := by
  have hh (i) : f i ^ 2 ≤ B^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf i) _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp only [Slot,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,count]
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hj _)

end JetTrace

namespace Family.Base

open JetTrace
open Energy (graphForm)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Family.Base W F A)
variable {x : X} {q j : ℕ}

theorem graph_mdifferentiable (hx : x ∈ I.cut.B) : MDifferentiableAt S L I.graphPoint x := by
  have hh : ContDiffOn ℝ ∞ I.cut.graph I.cut.B := I.cut.smoothh.prodMk contDiffOn_id
  have he : ContMDiffOn S L ∞ I.graphPoint I.cut.B :=
    I.cap.R.Y_smooth.comp hh.contMDiffOn (fun _ hw => I.cut_sub (I.cut.graph_sub hw))
  exact (he.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)

theorem graph_normal_sq (hx : x ∈ I.cut.B) :
    Observer.form (I.cap.R.g (I.graphPoint x)).toBilinForm (I.graphUnit x)
      (I.graphUnit x) (I.graphUnit x) = 1 := by
  rw [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,(I.graph_normal hx).1]
  norm_num

theorem graph_tangent_sq (hx : x ∈ I.cut.B) (v : X) (hv : graphForm I.cut x v v = 1) :
    let V := mfderiv S L I.graphPoint x v
    Observer.form (I.cap.R.g (I.graphPoint x)).toBilinForm (I.graphUnit x) V V = 1 := by
  intro V
  have hh := (I.graph_normal hx).2.2 v
  have he : I.cap.R.g (I.graphPoint x) V (I.graphUnit x) = 0 :=
    (I.cap.R.C.metric.symm _ _ _).trans hh
  have hm : I.cap.R.g (I.graphPoint x) V V = 1 := (I.graph_metric hx v v).symm.trans hv
  rw [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,hm,ContinuousLinearMap.toBilinForm_apply,he]
  ring

/-- The derivative bound required only in unit directions of the graph observer. -/
def SlopeEstimate (j q : ℕ) : Prop :=
  ∀ x ∈ I.cut.B, ∀ (J : Fin (4+q) → Slot) (V : TangentSpace L (I.graphPoint x)),
    Observer.form (I.cap.R.g (I.graphPoint x)).toBilinForm (I.graphUnit x) V V = 1 →
    |mvfderiv L (I.cap.R.w q J) (I.graphPoint x) V| ≤ I.slopeBound j q x

variable (hd : I.SlopeEstimate j q)
include hd

theorem transverse_size (hx : x ∈ I.cut.B) (hj : q+1 ≤ j) :
    √(∑ m, (mvfderiv L (I.cap.R.w q m) (I.graphPoint x) (I.graphUnit x)) ^ 2) ≤
      arrayCost j * I.slopeBound j q x := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (arrayCost_pos _).le (I.slopeBound_nonneg _ _ _),?_⟩
  have hh := component_bound (q := q) (Nat.le_of_succ_le hj)
    (fun m => mvfderiv L (I.cap.R.w q m) (I.graphPoint x) (I.graphUnit x))
    (fun m => hd x hx m _ (I.graph_normal_sq hx))
  rw [mul_pow,arrayCost,Real.sq_sqrt (mul_nonneg (by norm_num) (count_pos _).le)]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (count_pos _).le (by norm_num)) (sq_nonneg _))

theorem tangent_size (hx : x ∈ I.cut.B) (hj : q+1 ≤ j) :
    √(∑ m, graphForm I.cut x (I.graphGrad (I.cap.R.w q) m x)
      (I.graphGrad (I.cap.R.w q) m x)) ≤ arrayCost j * I.slopeBound j q x := by
  obtain ⟨b,hb,he⟩ := I.graph_gradient_sq (I.cap.R.w q) hx
  rw [he]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (arrayCost_pos _).le (I.slopeBound_nonneg _ _ _),?_⟩
  have h (i : Fin 3) : (∑ m, fderiv ℝ (I.cap.R.w q m ∘ I.graphPoint) x (b i)^2) ≤
      count j * I.slopeBound j q x ^ 2 := by
    refine component_bound (q := q) (Nat.le_of_succ_le hj) _ fun m => ?_
    have hchain := mfderiv_comp_apply x ((I.cap.R.w_smooth q m).mdifferentiable _)
      (I.graph_mdifferentiable hx) (b i)
    rw [mfderiv_eq_fderiv] at hchain
    erw [hchain]
    exact hd x hx m _
      (I.graph_tangent_sq hx _ ((hb i i).trans (if_pos rfl)))
  rw [mul_pow,arrayCost,Real.sq_sqrt (mul_nonneg (by norm_num) (count_pos _).le)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

end Family.Base
end Curvature.Registration
