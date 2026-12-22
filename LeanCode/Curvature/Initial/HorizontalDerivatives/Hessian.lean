import Curvature.Initial.HorizontalDerivatives.Hessian.Real
import Curvature.Initial.HorizontalDerivatives.Gradient
import Curvature.Initial.HorizontalTensor.Derivative

/-!
# Scalar Hessians from the first-order tensor estimate

Combine the two real extensions into one ambient complex vector.
The metric length combines the two parts in quadrature, whereas
the horizontal norm is the sum of the three Cartesian components.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip (Slot Regular)
open ForcedStrip.Leaf (ComplexField part combined derivativeColumns columnSize columnNorm hessianSize)
open ForcedStrip.Norms (leafLp)
open ForcedStrip.LapseMultipliers (vectorIndex vector_length vector_deriv)

def array (F : Phase) (g : Field) (w : Sphere) (s : ℝ) (φ : Ambient → ℂ) : ComplexField 1 0 :=
  fun i x => (vector F g w s (Complex.re ∘ φ) x (vectorIndex i) : ℂ) +
    Complex.I * vector F g w s (Complex.im ∘ φ) x (vectorIndex i)

def hessianCost (C : ℝ) := HorizontalTensor.cost C 1 0 * gradientCost C

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)
local notation "φX" => (fun y => F.X w (s,y))
local notation "γ" => F.gamma g w s
local notation "P" => F.push w s
local notation "Γ" => Chart.christoffel (field g)
local notation "Γ₀" => Chart.christoffel (field γ)

variable {φ : Ambient → ℂ} (hφ : Smooth F w s φ)
include h hφ

theorem array_smooth : SmoothRow F w s (array F g w s φ) := by
  intro i
  have he (L : ℂ →L[ℝ] ℝ) := Complex.ofRealCLM.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (vectorIndex i)).contDiff.comp
      (vector_smooth h (smooth_part hφ L)))
  exact smooth_of_global ((he Complex.reCLM).add ((he Complex.imCLM).const_smul Complex.I))

theorem array_norm :
    hRow F w s 1 (array F g w s φ) =
      hRow F w s 1 (ForcedStrip.Leaf.gradient F g w φ) := by
  refine Fintype.sum_equiv vectorIndex _ _ fun i => ?_
  have he : pull F w s (array F g w s φ i) =
      pull F w s (ForcedStrip.Leaf.gradient F g w φ (vectorIndex i)) := by
    funext y
    have hr := vector_eq h (smooth_part hφ Complex.reCLM) y
    have hi := vector_eq h (smooth_part hφ Complex.imCLM) y
    change (vector F g w s (Complex.reCLM ∘ φ) (φX y) (vectorIndex i) : ℂ) +
      Complex.I * vector F g w s (Complex.imCLM ∘ φ) (φX y) (vectorIndex i) = _
    rw [hr,hi]
    rfl
  exact congrArg (size 1) he

theorem column_eq (y : Plane) :
    columnSize g (derivativeColumns F g w (array F g w s φ)) (φX y) ^ 2 =
      F.vectorPLength g w (vector F g w s (Complex.re ∘ φ)) (φX y) ^ 2 +
      F.vectorPLength g w (vector F g w s (Complex.im ∘ φ)) (φX y) ^ 2 := by
  let V := vector F g w s (Complex.re ∘ φ)
  let W := vector F g w s (Complex.im ∘ φ)
  let A := array F g w s φ
  have hv : Regular (F.S w) V := fun x _ => ⟨univ,V,isOpen_univ,mem_univ x,
    (vector_smooth h (smooth_part hφ Complex.reCLM)).contDiffOn,fun _ _ => rfl⟩
  have hw : Regular (F.S w) W := fun x _ => ⟨univ,W,isOpen_univ,mem_univ x,
    (vector_smooth h (smooth_part hφ Complex.imCLM)).contDiffOn,fun _ _ => rfl⟩
  let r := ForcedStrip.LapseMultipliers.vector
  have hr : part Complex.re A = r ∘ V := by
    funext x
    apply PiLp.ext
    intro i
    change ((V x (vectorIndex i) : ℂ) + Complex.I * W x (vectorIndex i)).re = V x (vectorIndex i)
    simp
  have hi : part Complex.im A = r ∘ W := by
    funext x
    apply PiLp.ext
    intro i
    change ((V x (vectorIndex i) : ℂ) + Complex.I * W x (vectorIndex i)).im = W x (vectorIndex i)
    simp
  have hx := (mem F w h.time y).1
  let x := φX y
  let D := derivativeColumns F g w A
  have hd (i : Fin 2) :
      ForcedStrip.Leaf.tensorSize g (D i) x ^ 2 =
        Continuity.length (g x) (F.vectorD g w V x (F.leafFrame g w x i))^2 +
        Continuity.length (g x) (F.vectorD g w W x (F.leafFrame g w x i))^2 := by
    have he (j : ForcedStrip.Slot 1 0) : D i j x =
        (r (F.vectorD g w V x (F.leafFrame g w x i)) j : ℂ) +
        Complex.I * r (F.vectorD g w W x (F.leafFrame g w x i)) j := by
      unfold D derivativeColumns
      rw [hr,hi]
      exact congrArg₂ (fun v w : ForcedStrip.AmbientTensor 1 0 => (v j : ℂ) + Complex.I * w j)
        (vector_deriv hv hx _) (vector_deriv hw hx _)
    have h₁ : part Complex.re (D i) x = r (F.vectorD g w V x (F.leafFrame g w x i)) := by
      apply PiLp.ext
      intro j
      change (D i j x).re = _
      simp [he]
    have h₂ : part Complex.im (D i) x = r (F.vectorD g w W x (F.leafFrame g w x i)) := by
      apply PiLp.ext
      intro j
      change (D i j x).im = _
      simp [he]
    rw [ForcedStrip.Leaf.tensorSize,combined,Real.sq_sqrt (by positivity)]
    simp only [ForcedStrip.Norms.magnitude,h₁,h₂,r,vector_length (h.metric x)]
  rw [columnSize,Phase.vectorPLength,Phase.vectorPLength,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hd i

theorem pointwise (y : Plane) :
    hessianSize F g w φ (φX y) ≤ columnSize g (derivativeColumns F g w (array F g w s φ)) (φX y) := by
  apply le_of_sq_le_sq _ (show 0 ≤ columnSize _ _ _ from Real.sqrt_nonneg _)
  rw [column_eq h hφ,hessianSize,combined,Real.sq_sqrt (by positivity)]
  exact add_le_add (hessian_square h (smooth_part hφ Complex.reCLM) y)
    (hessian_square h (smooth_part hφ Complex.imCLM) y)

theorem hessian (hf : hSize F w s 2 φ < ⊤) :
    leafLp F g w s 2 (hessianSize F g w φ) ≤
      ENNReal.ofReal (hessianCost C) * hSize F w s 2 φ := by
  have hg := gradient_classical h (show (2:ℝ) ∈ Icc (-1/2:ℝ) 2 by norm_num) hφ hf
  rw [show (2:ℝ)-1 = 1 by norm_num,← array_norm h hφ] at hg
  have ha := HorizontalTensor.derivative h (array_smooth h hφ)
    (hg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf))
  rw [hessianCost,ENNReal.ofReal_mul (zero_le_one.trans (HorizontalTensor.cost_one ..)),mul_assoc]
  refine le_trans (b := columnNorm F g w s (derivativeColumns F g w (array F g w s φ))) ?_
    (ha.trans (mul_le_mul_right hg _))
  refine eLpNorm_mono_real (fun y => ?_)
  rw [Phase.pullScalar,Real.norm_of_nonneg (show 0 ≤ hessianSize F g w φ (φX y) from Real.sqrt_nonneg _)]
  exact pointwise h hφ y

end Curvature.Initial.HorizontalDerivatives
