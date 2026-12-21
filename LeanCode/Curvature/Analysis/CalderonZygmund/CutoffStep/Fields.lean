import Curvature.Analysis.CalderonZygmund.Frozen
import Curvature.Weighted.EllipticNorms.Arrays
import Curvature.Sobolev.LocalSmoothness.Cutoff

/-!
# The localized gradient and its ordered weak derivative

The global weak product formula only needs local square integrability.
A real-linear map into the complex numbers puts the two scalar cases
in the same ambient space before applying this formula.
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

def localized (O : Region) (χ : X → ℝ) (u : X → E) (j : Fin 3) (x : X) :=
  χ x • L (gradient O u x j)

def leading (O : Region) (χ : X → ℝ) (u : X → E) (x : X) : Hessian :=
  WithLp.toLp 2 fun a => χ x • L (Weighted.hessian O u x a.1 a.2)

def lower (O : Region) (χ : X → ℝ) (u : X → E) (x : X) : Hessian :=
  WithLp.toLp 2 fun a => classicalGradient χ x a.1 • L (gradient O u x a.2)

theorem leading_symm (O : Region) (χ : X → ℝ) (u : X → E) (x : X) (i j : Fin 3) :
    leading L O χ u x (i,j) = leading L O χ u x (j,i) := by
  simp only [leading,PiLp.toLp_apply,Weighted.hessian,add_comm (Mixed.unitIndex i)]

variable [CompleteSpace E] (hu : LocalSobolev O 2 u)
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (ht : tsupport χ ⊆ O)

include hu

theorem gradient_local (j : Fin 3) : LocalSquare O (fun x => L (gradient O u x j)) :=
  fun K hK hc => (((hu.of_le (by decide : 1 ≤ 2)).gradient_local K hK hc).eval_piLp j
    ).continuousLinearMap_comp L

theorem hessian_local (i j : Fin 3) : LocalSquare O (fun x => L (Weighted.hessian O u x i j)) :=
  fun K hK hc => (((hu.hessian_local K hK hc).eval_piLp i).eval_piLp j).continuousLinearMap_comp L

include hχ hk ht

theorem localized_mem (j : Fin 3) : MemLp (localized L O χ u j) 2 volume :=
  (gradient_local L hu j).cutoff hχ hk ht

theorem leading_mem : MemLp (leading L O χ u) 2 volume :=
  memLp_piLp_iff.mpr fun a => (hessian_local L hu a.1 a.2).cutoff hχ hk ht

theorem lower_mem : MemLp (lower L O χ u) 2 volume := by
  refine memLp_piLp_iff.mpr fun a => ?_
  let d (x : X) := fderiv ℝ χ x (axis a.1)
  have hc : ContDiff ℝ ∞ d :=
    (hχ.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiff_const
  have hs : tsupport d ⊆ tsupport χ := tsupport_fderiv_apply_subset ℝ _
  have hk' : HasCompactSupport d :=
    (show IsCompact (tsupport χ) from hk).of_isClosed_subset (isClosed_tsupport _) hs
  exact (gradient_local L hu a.2).cutoff hc hk' (hs.trans ht)

theorem rows : Rows (localized L O χ u) (leading L O χ u + lower L O χ u) := by
  intro i j
  let proj := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => E) j
  have hd := (hu.weak_derivative_gradient.2 i).postcomp (L.comp proj)
  exact hd.compact_product (gradient_local L hu j) (hessian_local L hu i j) hχ hk ht

end Curvature.Elliptic.CZ.CutoffStep
