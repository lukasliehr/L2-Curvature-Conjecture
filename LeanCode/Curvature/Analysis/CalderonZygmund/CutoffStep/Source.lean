import Curvature.Analysis.CalderonZygmund.CutoffStep.Variable
import Curvature.Analysis.CalderonZygmund.CutoffStep.Norms

/-!
# The scalar source and coefficient error

Use the zero extension of the coefficient difference. Neither the
coefficient nor the weak derivative representatives are constrained
outside the given open set.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.CutoffStep
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Frozen (Data trace curl Rows)

open Weighted (Region vol gradient LocalSobolev)
open Sobolev (classicalGradient LocalSquare)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Region} {u : X → E} {χ : X → ℝ} (L : E →L[ℝ] ℂ)

def source (O : Region) (χ : X → ℝ) (a : X → Mat 3 ℝ) (u : X → E) (x : X) :=
  χ x • ∑ i, ∑ j, a x i j • Weighted.hessian O u x i j

def extended (L : E →L[ℝ] ℂ) (O : Region) (f : X → E) := L ∘ (O : Set X).indicator f

theorem extended_mem {q : ℝ≥0∞} {f : X → E} (hf : MemLp f q (vol O)) :
    MemLp (extended L O f) q volume :=
  ((memLp_indicator_iff_restrict O.isOpen.measurableSet).mpr hf).continuousLinearMap_comp L

theorem extended_size (hL : ∀ v, ‖L v‖ = ‖v‖) (O : Region) (f : X → E) (q : ℝ≥0∞) :
    eLpNorm (extended L O f) q volume = eLpNorm f q (vol O) := by
  rw [restricted_norm O.isOpen.measurableSet]
  exact eLpNorm_congr_norm_ae (.of_forall fun x => hL _)

theorem source_trace (O : Region) (χ : X → ℝ) (a : X → Mat 3 ℝ) (u : X → E) (x : X) :
    L (source O χ a u x) = trace (a x) (leading L O χ u x) := by
  simp only [source,leading,trace,map_smul,map_sum,Finset.smul_sum,PiLp.toLp_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm (χ x) (a x i j),Complex.real_smul]

theorem error_trace (a A : Mat 3 ℝ) (W : Hessian) :
    trace a W - trace (a-A) W = trace A W := by
  simp only [trace,Matrix.sub_apply,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib,
    sub_sub_cancel]

theorem source_eq (a : X → Mat 3 ℝ) (A : Mat 3 ℝ) (u : X → E) (ht : tsupport χ ⊆ O) :
    extended L O (source O χ a u) -
      variableTrace ((O : Set X).indicator (fun x => a x - A)) (leading L O χ u) =
    fun x => trace A (leading L O χ u x) := by
  funext x
  simp only [Pi.sub_apply,extended,Function.comp_apply,variableTrace]
  by_cases hx : x ∈ (O : Set X)
  · rw [indicator_of_mem hx,indicator_of_mem hx,source_trace,error_trace]
  · have hz := image_eq_zero_of_notMem_tsupport (f := χ) (fun h => hx (ht h))
    simp [indicator_of_notMem hx,trace,leading,hz]

end Curvature.Elliptic.CZ.CutoffStep
