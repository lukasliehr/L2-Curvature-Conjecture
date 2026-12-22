import Curvature.Optical.Bootstrap.Resolvent.Summands.Basic
import Curvature.Optical.Massive.Correction.Bilinear.Read

/-!
# Real coordinates and the rotation on covectors

For `st:fd112-2:resolvent`, both blocks have the same complex
covector summand. A length-one word records its single lower index.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X)
open Sharp.Frame (ListSpace Word)
open Massive (Covector turn turnCovector)
open Massive.Commutator (tensorS)
open Massive.Correction.Bilinear (read read_apply norm_read)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace Columns

variable {ι : Type} [Fintype ι]

def includeReal : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => (u i : ℂ)
    map_add' u v := PiLp.ext fun i => Complex.ofReal_add (u i) (v i)
    map_smul' c u := PiLp.ext fun i => map_smul Complex.ofRealCLM c (u i) }

def takeReal : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => (u i).re
    map_add' u v := PiLp.ext fun i => map_add Complex.reCLM (u i) (v i)
    map_smul' c u := PiLp.ext fun i => map_smul Complex.reCLM c (u i) }

theorem includeReal_apply (u : EuclideanSpace ℝ ι) (i : ι) :
    includeReal u i = (u i : ℂ) := rfl

theorem takeReal_apply (u : EuclideanSpace ℂ ι) (i : ι) :
    takeReal u i = (u i).re := rfl

theorem norm_includeReal (u : EuclideanSpace ℝ ι) : ‖includeReal u‖ = ‖u‖ := by
  simp only [PiLp.norm_eq_of_L2,includeReal_apply,Complex.norm_real]

theorem takeReal_le (u : EuclideanSpace ℂ ι) : ‖takeReal u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (Complex.abs_re_le_norm (u i)) 2

def includeOne : ListSpace 1 →L[ℝ] Covector := includeReal.comp read

def takeOne : Covector →L[ℝ] ListSpace 1 :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun w => (u (w 0)).re
    map_add' u v := PiLp.ext fun w => map_add Complex.reCLM (u (w 0)) (v (w 0))
    map_smul' c u := PiLp.ext fun w => map_smul Complex.reCLM c (u (w 0)) }

theorem includeOne_apply (u : ListSpace 1) (i : Fin 2) :
    includeOne u i = (u ![i] : ℂ) := rfl

theorem takeOne_apply (w : Covector) (i : Fin 2) :
    takeOne w ![i] = (w i).re := rfl

theorem norm_includeOne (u : ListSpace 1) : ‖includeOne u‖ = ‖u‖ :=
  (norm_includeReal (read u)).trans (norm_read u)

theorem takeOne_le (w : Covector) : ‖takeOne w‖ ≤ ‖w‖ := by
  rw [← norm_read]
  exact takeReal_le w

theorem one_ext {u v : ListSpace 1} (h : ∀ i, u ![i] = v ![i]) : u = v := by
  apply PiLp.ext
  intro w
  rw [show w = ![w 0] from by funext i; fin_cases i; rfl]
  exact h _

theorem take_include (u : ListSpace 1) : takeOne (includeOne u) = u :=
  one_ext fun _ => rfl

theorem tensorS_one (u : ListSpace 1) (i : Fin 2) :
    tensorS ℝ 1 u ![i] = -(∑ j, turn j i * u ![j]) := by
  have he (j : Fin 2) : Function.update ![i] 0 j = ![j] := by
    funext k
    fin_cases k
    simp
  change -(Hodge.Components.action turn u ![i]) = _
  simp only [Hodge.Components.action_apply,Fin.sum_univ_one,he,Matrix.cons_val_zero,smul_eq_mul]

theorem include_turn (u : ListSpace 1) : turnCovector (includeOne u) = includeOne (tensorS ℝ 1 u) := by
  apply PiLp.ext
  intro i
  simp only [Massive.turnCovector_apply,includeOne_apply,tensorS_one,Complex.real_smul,
    Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul]

theorem take_turn (w : Covector) : takeOne (turnCovector w) = tensorS ℝ 1 (takeOne w) := by
  apply one_ext
  intro i
  simp [Massive.turnCovector_apply,takeOne_apply,tensorS_one,Complex.real_smul]

end Columns
end Curvature.Optical.Bootstrap.Resolvent
