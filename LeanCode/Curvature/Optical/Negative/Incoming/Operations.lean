import Curvature.Optical.Negative.Torsion.Products
import Curvature.Optical.Negative.Torsion.Covector

/-!
# Screen gradients and products

Lemma 75.42 (`st:fd109-2:incoming-full`). The screen gradient
projects the derivative direction as well as the old covariant
slots. The ordered product contracts the two adjacent slots.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField
open Tensor (oneFormEquiv ofBilinear)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M} {r : ℕ}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

def screenDerivative (b : Basis ι ℝ E) (F : Tensor.Field E M 0 r) : Tensor.Field E M 0 (r+1) :=
  s.projectForm (Tensor.covariantDerivative b hg F)

theorem isForm_screenDerivative {F : Tensor.Field E M 0 r} (hF : s.IsForm b F) :
    s.IsForm b (s.screenDerivative b F) :=
  s.isForm_project (Tensor.smooth_covariantDerivative hg s.isOpen hF.1)

theorem screenDerivative_apply (b : Basis ι ℝ E) (F : Tensor.Field E M 0 r)
    (X : TangentField E M) (hx : X p ∈ (s.fibre p).plane) :
    Tensor.insert 0 (X p) (s.screenDerivative b F p) = s.derivative b X F p := by
  letI := tangent_finite I p
  apply Optical.ext
  intro v
  rw [value_insert, screenDerivative, s.projectForm_value, derivative, s.projectForm_value,
    Tensor.covAlong, ← Tensor.covariantDerivative_insert, value_insert]
  refine congrArg (value _) ?_
  funext i
  cases i using Fin.cases with
  | zero => exact (s.fibre p).proj_eq hx
  | succ i => simp only [Function.comp_apply, Fin.cons_succ]

theorem insert_two {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : Tensor V 0 2) (x : V) :
    oneFormEquiv V (Tensor.insert 0 x F) = bilinear F x := by
  ext y
  rw [← value_one _ (fun _ => y), value_insert, bilinear_apply]
  exact congrArg (value F) (by funext i; fin_cases i <;> rfl)

theorem gradient_apply (b : Basis ι ℝ E) (F : Tensor.Field E M 0 1)
    (X : TangentField E M) (hx : X p ∈ (s.fibre p).plane) (y : TangentSpace I p) :
    letI := tangent_finite I p
    bilinear (s.screenDerivative b F p) (X p) y = oneFormEquiv _ (s.derivative b X F p) y := by
  letI := tangent_finite I p
  rw [← insert_two, s.screenDerivative_apply b F X hx]

/-- Covariant tensor product of two one-forms. -/
def outer (u v : Tensor.Field E M 0 1) : Tensor.Field E M 0 2 :=
  s.projectForm fun p =>
    letI := tangent_finite I p
    ofBilinear ((oneFormEquiv _ (u p)).smulRight (oneFormEquiv _ (v p)))

theorem outer_apply (u v : Tensor.Field E M 0 1) (x y : (s.fibre p).plane) :
    letI := tangent_finite I p
    bilinear (s.outer u v p) x y = oneFormEquiv _ (u p) x.val * oneFormEquiv _ (v p) y.val := by
  letI := tangent_finite I p
  rw [bilinear_apply, outer, s.projectForm_value, value_bilinear]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Screen.proj_eq _ x.property, Screen.proj_eq _ y.property, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul]

theorem isForm_outer {u v : Tensor.Field E M 0 1} (hu : s.IsForm b u) (hv : s.IsForm b v) :
    s.IsForm b (s.outer u v) := by
  apply s.isForm_project
  apply regular_of_values b s.isOpen
  intro W ho hw X hX
  have ha := smooth_value (X := fun _ => X 0) ho (regular_mono hu.1 hw) (fun _ => hX 0)
  have hc := smooth_value (X := fun _ => X 1) ho (regular_mono hv.1 hw) (fun _ => hX 1)
  refine (ha.mul hc).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [value_bilinear, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
    Pi.mul_apply, value_one, value_one]

def orderedProduct (F G : Tensor.Field E M 0 2) : Tensor.Field E M 0 2 :=
  s.projectForm fun p =>
    letI := tangent_finite I p
    ofBilinear (LinearMap.comp (bilinear (G p)) ((s.fibre p).sharpLeft (F p)))

theorem orderedProduct_apply (F G : Tensor.Field E M 0 2) (x y : (s.fibre p).plane) :
    letI := tangent_finite I p
    bilinear (s.orderedProduct F G p) x y =
      bilinear (G p) ((s.fibre p).sharpLeft (F p) x.val) y.val := by
  letI := tangent_finite I p
  rw [bilinear_apply, orderedProduct, s.projectForm_value, value_bilinear]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Screen.proj_eq _ x.property, Screen.proj_eq _ y.property, LinearMap.comp_apply]

theorem orderedProduct_sum (hp : p ∈ U) (F G : Tensor.Field E M 0 2)
    {e : Basis ι ℝ (s.fibre p).plane} (he : Observer.OrthoFrame (s.fibre p).gamma e)
    (x y : (s.fibre p).plane) :
    letI := tangent_finite I p
    bilinear (s.orderedProduct F G p) x y =
      ∑ i, bilinear (F p) x (e i) * bilinear (G p) (e i) y := by
  letI := tangent_finite I p
  rw [s.orderedProduct_apply, (s.validAt hp).sharpLeft_sum he]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem isForm_orderedProduct {F G : Tensor.Field E M 0 2} (hF : s.IsForm b F)
    (hG : s.IsForm b G) : s.IsForm b (s.orderedProduct F G) := by
  apply s.isForm_project
  apply regular_of_values b s.isOpen
  intro W ho hw X hX
  let t := s.restrict ho hw
  let H : Tensor.Field E M 0 1 := fun q => Tensor.insert 0 (X 0 q) (F q)
  have hH : Tensor.RegularOn b ∞ H W := Tensor.smooth_insert ho (hX 0) (regular_mono hF.1 hw)
  let Y : Fin 2 → TangentField E M := ![t.sharp H,X 1]
  have hY (i) : SmoothOn (Y i) W := by
    fin_cases i
    · exact (t.isVector_sharp hH).1
    · exact hX 1
  refine (smooth_value ho (regular_mono hG.1 hw) hY).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [value_bilinear, value_two, LinearMap.comp_apply]
  dsimp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one, sharp, project, H]
  rw [insert_two]
  rfl

end Curvature.Optical.ScreenField
