import Curvature.Initial.TrialCurvature.Basic

/-!
# Scalar derivatives at a fixed graph label

For `st:fd067-2:curvature`, the value and derivative bounds are
pointwise. All product rules below concern a single horizontal
direction with the graph time fixed, also on the two caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

structure Jet (i : Fin 2) (w : Label) (F : Label → ℝ) (A B : ℝ) : Prop where
  diff : DifferentiableAt ℝ (fun y => F (w.1,y)) w.2
  value : |F w| ≤ A
  bound : |spatial i F w| ≤ B

namespace Jet

variable {i : Fin 2} {F G : Label → ℝ} {a b d e : ℝ}

theorem formula (h : Jet i w F a b) :
    spatial i F w = fderiv ℝ (fun y => F (w.1,y)) w.2 (axis i) :=
  h.diff.lineDeriv_eq_fderiv

theorem mono (h : Jet i w F a b) (ha : a ≤ d) (hb : b ≤ e) : Jet i w F d e :=
  ⟨h.diff,h.value.trans ha,h.bound.trans hb⟩

theorem congr (h : Jet i w F a b) (he : ∀ y, F (w.1,y) = G (w.1,y)) : Jet i w G a b := by
  have hh : (fun y => F (w.1,y)) = fun y => G (w.1,y) := funext he
  refine ⟨hh ▸ h.diff,(congrArg abs (he w.2).symm).trans_le h.value,?_⟩
  rw [spatial,← hh]
  exact h.bound

theorem neg (h : Jet i w F a b) : Jet i w (fun z => -F z) a b := by
  refine ⟨h.diff.neg,by simpa using h.value,?_⟩
  erw [spatial,h.diff.neg.lineDeriv_eq_fderiv,fderiv_neg,neg_apply,abs_neg]
  rw [← h.formula]
  exact h.bound

theorem add (h : Jet i w F a b) (k : Jet i w G d e) :
    Jet i w (fun z => F z + G z) (a+d) (b+e) := by
  refine ⟨h.diff.add k.diff,(abs_add_le ..).trans (add_le_add h.value k.value),?_⟩
  erw [spatial,(h.diff.add k.diff).lineDeriv_eq_fderiv,fderiv_add h.diff k.diff,
    add_apply,← h.formula,← k.formula]
  exact (abs_add_le ..).trans (add_le_add h.bound k.bound)

theorem sub (h : Jet i w F a b) (k : Jet i w G d e) :
    Jet i w (fun z => F z - G z) (a+d) (b+e) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem product_eq (h : Jet i w F a b) (k : Jet i w G d e) :
    spatial i (fun z => F z * G z) w = F w * spatial i G w + G w * spatial i F w := by
  erw [spatial,(h.diff.mul k.diff).lineDeriv_eq_fderiv,fderiv_mul h.diff k.diff,
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,← h.formula,← k.formula]

theorem mul (h : Jet i w F a b) (k : Jet i w G d e) :
    Jet i w (fun z => F z * G z) (a*d) (a*e+d*b) := by
  have ha := (abs_nonneg _).trans h.value
  have hd := (abs_nonneg _).trans k.value
  refine ⟨h.diff.mul k.diff,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul h.value k.value (abs_nonneg _) ha
  rw [h.product_eq k]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h.value k.bound (abs_nonneg _) ha)
    (mul_le_mul k.value h.bound (abs_nonneg _) hd)

theorem sum {n : ℕ} {Y : Fin n → Label → ℝ} (h : ∀ j, Jet i w (Y j) a b) :
    Jet i w (fun z => ∑ j, Y j z) (n*a) (n*b) := by
  have hd : DifferentiableAt ℝ (fun y => ∑ j, Y j (w.1,y)) w.2 :=
    DifferentiableAt.fun_sum fun j _ => (h j).diff
  refine ⟨hd,ConnectionTrace.sum_bound (fun j => (h j).value),?_⟩
  rw [spatial,hd.lineDeriv_eq_fderiv,fderiv_fun_sum (fun j _ => (h j).diff),sum_apply]
  exact ConnectionTrace.sum_bound (fun j => by rw [← (h j).formula]; exact (h j).bound)

theorem const (i : Fin 2) (w : Label) (r : ℝ) :
    Jet i w (fun _ => r) |r| 0 := by
  refine ⟨differentiableAt_const _,le_rfl,?_⟩
  rw [spatial,(differentiableAt_const _).lineDeriv_eq_fderiv,fderiv_const_apply,zero_apply,abs_zero]

theorem of_line {t : ℝ} (hd : DifferentiableAt ℝ (fun y => F (w.1,y)) w.2)
    (ht : HasLineDerivAt ℝ (fun y => F (w.1,y)) t w.2 (axis i))
    (hf : |F w| ≤ a) (hb : |t| ≤ b) : Jet i w F a b :=
  ⟨hd,hf,by rw [spatial,ht.lineDeriv]; exact hb⟩

end Jet

section Majorant
variable (c : ℝ) (g k : Field) (f dt : Label → ℝ) (w : Label)
local notation "Z" => lowerOrder c g k f dt w
local notation "R" => forcing c g k f dt w

theorem lower_terms :
    thetaSize c g f dt w + partialLength g (Φ f w) ≤ Z ∧
    thetaSize c g f dt w ≤ Z ∧ partialLength g (Φ f w) ≤ Z ∧
    tensorLength g k (Φ f w) ≤ Z ∧ gradLength c g f dt w ≤ Z ∧
      IncomingCoefficients.change g f w ≤ Z := by
  have ht : 0 ≤ thetaSize c g f dt w := Real.sqrt_nonneg _
  have hp : 0 ≤ partialLength g (Φ f w) := Real.sqrt_nonneg _
  have hk : 0 ≤ tensorLength g k (Φ f w) := Real.sqrt_nonneg _
  have ha : 0 ≤ gradLength c g f dt w := Real.sqrt_nonneg _
  have hc : 0 ≤ IncomingCoefficients.change g f w := Real.sqrt_nonneg _
  unfold lowerOrder
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem forcing_terms :
    ricciLength g (Φ f w) ≤ R ∧ derivativeLength g k (Φ f w) ≤ R ∧
    secondPartialLength g (Φ f w) ≤ R ∧ gradLength c g f dt w ≤ R ∧
    D2aLength c g f dt w ≤ R ∧ Z^2 ≤ R := by
  have ht : 0 ≤ ricciLength g (Φ f w) := Real.sqrt_nonneg _
  have hp : 0 ≤ derivativeLength g k (Φ f w) := Real.sqrt_nonneg _
  have hk : 0 ≤ secondPartialLength g (Φ f w) := Real.sqrt_nonneg _
  have ha : 0 ≤ gradLength c g f dt w := Real.sqrt_nonneg _
  have hc : 0 ≤ D2aLength c g f dt w := Real.sqrt_nonneg _
  unfold forcing
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [sq_nonneg Z]

end Majorant
end Curvature.Initial.TrialCurvature
