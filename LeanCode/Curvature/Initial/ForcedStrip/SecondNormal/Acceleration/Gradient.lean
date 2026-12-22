import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Angular

/-!
# Tangential derivatives of the first lapse gradient

Lemma 49.26 (`st:initial-angular:Z-bounds`), part 1. Identify the
column norm used in (P3)(vii) with the actual tangential derivative
of a real vector field. Order one of the projected gradient is
controlled by order two of the lapse variation.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Phase (coordinate)
open Norms (timeMeasure leafH mixedH leafLp stripSup stripLp mixedComponents
  magnitude components componentsH)
open LapseMultipliers (vector vector_length vector_deriv)
open FirstNormal.Bulk (Estimate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁)

local notation "v" => F.v w g d
local notation "t" => F.dP g w v
local notation "D" => (ENNReal.ofReal C₁ * ENNReal.ofReal ε)
local notation "L" => ENNReal.ofReal CL

theorem real_columns {i j : ℕ} (F : Phase) (g : Field) (w : Sphere) (s : ℝ)
    (U : Ambient → AmbientTensor i j) :
    Leaf.columnNorm F g w s (Leaf.derivativeColumns F g w (Leaf.ofReal (components U))) =
      leafLp F g w s 2 (F.tensorPLength g w U) := by
  let A := Leaf.ofReal (components U)
  have hr : Leaf.part Complex.re A = U := rfl
  have hi : Leaf.part Complex.im A = 0 := rfl
  have hd (l : Fin 2) : Leaf.derivativeColumns F g w A l =
      Leaf.ofReal (components (fun z => F.tensorD g w U z (F.leafFrame g w z l))) := by
    funext a z
    have hz : F.tensorD g w (0 : Ambient → AmbientTensor i j) z (F.leafFrame g w z l) = 0 := by
      simp [Phase.tensorD,entries,array,Tensor.covar_apply]
      rfl
    simp only [Leaf.derivativeColumns,hr,hi,hz,Leaf.ofReal,components]
    simp
  change leafLp F g w s 2 (Leaf.columnSize g (Leaf.derivativeColumns F g w A)) = _
  apply congrArg (leafLp F g w s 2)
  funext x
  simp only [Leaf.columnSize,hd,Leaf.tensorSize_ofReal,magnitude,Phase.tensorPLength]

include H

theorem vector_columns (hs : s ∈ times 2) {V : Ambient → Ambient}
    (hV : Regular (F.S w) V) :
    Leaf.columnNorm F g w s (Leaf.derivativeColumns F g w (Leaf.ofReal (components (vector ∘ V)))) =
      leafLp F g w s 2 (F.vectorPLength g w V) := by
  rw [real_columns]
  refine eLpNorm_congr_ae (.of_forall fun y => ?_)
  have hx := F.mem w (z := (s,y)) ⟨hs,trivial⟩
  simp only [Phase.pullScalar,Phase.tensorPLength,vector_deriv hV hx,
    vector_length (H.ambient.data.positive _),Phase.vectorPLength]

theorem gradient_leaf (d : Direction w) (hs : s ∈ times 2) :
    leafLp F g w s 2 (F.vectorPLength g w (F.dP g w (F.v w g d))) ≤
      L^2 * leafH F w s 2 (F.v w g d) := by
  have hv := H.inverse.regular_v H.ambient d
  have ht := VectorTrace.regular_dP H hv
  have hm := FirstNormal.gradient_one H hv hs
  have hh : leafH F w s 2 (F.v w g d) < ⊤ := by
    obtain ⟨u,_,hr⟩ := H.finite.time w d
    rw [leafH,((hr s hs).lower (by norm_num : (2:ℝ) ≤ 3)).size_eq]
    exact enorm_lt_top
  have hd := H.calculus.leaf.norms.derivative w s hs τ.vector
    (Leaf.ofReal (components (vector ∘ F.dP g w (F.v w g d)))) _
    (Or.inl ⟨FirstNormal.Half.smooth_components (ht.post vector.contDiff) s,rfl⟩)
    (hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh))
  rw [vector_columns H hs ht,Leaf.hRow_ofReal] at hd
  rw [sq,mul_assoc]
  exact hd.trans (mul_le_mul_right hm _)

include hsmall hfirst

theorem derivative_gradient :
    Estimate F g w 2 (F.vectorPLength g w t) (2 * L^2 * D) := by
  have ht := VectorTrace.regular_dP H (H.inverse.regular_v H.ambient d)
  have hc := LapseMultipliers.tangent_continuous H ht
  refine ⟨hc,le_trans (VectorTrace.Bulk.strip_of_leaf H hsmall hc
    (show L^2 < ⊤ by finiteness) («v» := fun s => leafH F w s 2 (F.v w g d)) ?_)
    (mul_le_mul_right hfirst.v_two _)⟩
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ hs => gradient_leaf H d hs

end Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
