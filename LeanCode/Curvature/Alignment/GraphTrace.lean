import Curvature.Fourier.GraphTrace
import Curvature.Sobolev.Orthogonal
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Trace on the graph of the last coordinate

Lemma `st:alignment:graph-trace`. Rotate once to put the last
coordinate first in the trace theorem. A continuous representative
agrees with the vertical representative on every point of almost
every line. The same constant works for every real target.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Alignment.GraphTrace

open Sobolev (Domain L2Class Hs classicalGradient)
open Sobolev.Orthogonal (realPull)
open Fourier.HyperplaneTrace (realTest realModel Test)

variable {f : Domain 2 → ℝ} {Λ : ℝ} (hf : ContDiff ℝ ∞ f)

def inclusion (f : Domain 2 → ℝ) (y : Domain 2) : Domain 3 :=
  WithLp.toLp 2 ![y 0,y 1,f y]

def rotate : Domain 3 ≃ₗᵢ[ℝ] Domain 3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm

theorem rotate_graph (f : Domain 2 → ℝ) (y : Domain 2) :
    rotate (prependTime 2 (f y,y)) = inclusion f y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr (f y)) y 0
  · exact concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr (f y)) y 1
  · exact prependTime_first (f y) y

theorem derivative_le (f : Domain 2 → ℝ) (x : Domain 2) :
    ‖fderiv ℝ f x‖ ≤ ‖classicalGradient f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  have he : fderiv ℝ f x y = ⟪classicalGradient f x,y⟫_ℝ := by
    conv_lhs => rw [← Sobolev.sum_coord_axis y,map_sum]
    simp only [map_smul,smul_eq_mul,PiLp.inner_apply,Real.inner_apply,classicalGradient,
      mul_comm]
  rw [he]
  exact norm_inner_le_norm _ _

include hf in
theorem lipschitz (hΛ : 0 ≤ Λ)
    (hb : eLpNorm (classicalGradient f) ⊤ volume ≤ ENNReal.ofReal Λ) :
    LipschitzWith ⟨Λ,hΛ⟩ f := by
  have hc := Sobolev.classicalGradient_continuous (hf.of_le (by simp))
  have hi : (⨆ x, ‖classicalGradient f x‖ₑ) = eLpNorm (classicalGradient f) ⊤ volume := by
    rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
    exact iSup_eq_essSup fun x _ hx =>
      (isOpen_lt continuous_const hc.enorm).measure_ne_zero _ ⟨x,hx⟩
  refine lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) fun x =>
    NNReal.coe_le_coe.mp ((derivative_le f x).trans ?_)
  apply (ENNReal.ofReal_le_ofReal_iff hΛ).mp
  rw [ofReal_norm]
  exact (le_iSup (fun y => ‖classicalGradient f y‖ₑ) x).trans (hi.trans_le hb)

def cost := 2 + Fourier.GraphTrace.fourCost

theorem cost_pos : 0 < cost := add_pos (by norm_num) Fourier.GraphTrace.fourCost_pos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local notation "H" => Hs.realSpace 1 3 E
local notation "Y" => Hs.realSpace (1/2) 2 E
local notation "half" => (show (0:ℝ) ≤ 1/2 by norm_num)

def trace (hf : ContDiff ℝ ∞ f) : H →L[ℝ] Y :=
  (Fourier.GraphTrace.realHalf hf).comp (realPull rotate 1).toContinuousLinearMap

variable (hΛ : 0 ≤ Λ) (hb : eLpNorm (classicalGradient f) ⊤ volume ≤ ENNReal.ofReal Λ)

include hΛ hb

theorem physical (u : H) :
    Hs.realPhysical half (trace hf u) =
      Fourier.GraphTrace.trace (realModel 3 E) hf.continuous.measurable (realPull rotate 1 u) :=
  DFunLike.congr_fun (Fourier.GraphTrace.real_flat (E := E) hf (lipschitz hf hΛ hb)) _

theorem continuous_value {u : H} {F : Domain 3 → E} (hc : Continuous F)
    (he : ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] F) :
    ⇑(Hs.realPhysical half (trace hf u)) =ᵐ[volume] F ∘ inclusion f := by
  rw [physical hf hΛ hb]
  have hv := (Sobolev.Orthogonal.real_one rotate u).1.trans
    (rotate.measurePreserving.quasiMeasurePreserving.ae_eq_comp he)
  refine (Fourier.GraphTrace.continuous_value (realModel 3 E) hf.continuous.measurable
    (u := realPull rotate 1 u) (hc.comp rotate.continuous) hv).trans ?_
  exact .of_forall fun y => congrArg F (rotate_graph f y)

theorem test (φ : Test 3 E) :
    ⇑(Hs.realPhysical half (trace hf (realTest 1 φ))) =ᵐ[volume] φ ∘ inclusion f :=
  continuous_value hf hΛ hb φ.continuous (Fourier.HyperplaneTrace.real_value _ _)

theorem unique (T : H →L[ℝ] Y)
    (ht : ∀ φ : Test 3 E,
      ⇑(Hs.realPhysical half (T (realTest 1 φ))) =ᵐ[volume] φ ∘ inclusion f) :
    T = trace hf :=
  (realModel 3 E).unique fun φ =>
    Hs.realPhysical_injective half (Lp.ext ((ht φ).trans (test hf hΛ hb φ).symm))

theorem half_bound (u : H) : ‖trace hf u‖ ≤ 2*(1+Λ)*‖u‖ := by
  have ht : ‖Fourier.GraphTrace.realHalf (E := E) hf‖ ≤ (2:ℝ)^(-(1/2:ℝ)) * (1+Λ) :=
    Fourier.GraphTrace.real_half hf (lipschitz hf hΛ hb)
  have hc : (2:ℝ)^(-(1/2:ℝ)) ≤ 2 :=
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)).trans one_le_two
  refine ((Fourier.GraphTrace.realHalf hf).le_of_opNorm_le ht (realPull rotate 1 u)).trans ?_
  rw [LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (norm_nonneg _)

theorem bounds (u : H) :
    let v := Hs.realPhysical half (trace hf u)
    ‖trace hf u‖ ≤ 2*(1+Λ)*‖u‖ ∧ MemLp v 4 volume ∧
    ‖v‖ + (eLpNorm v 4 volume).toReal ≤ cost * (1+Λ) * ‖u‖ := by
  intro v
  have ht := half_bound hf hΛ hb u
  have hv : ‖v‖ ≤ ‖trace hf u‖ := (Hs.realPhysical_norm _ _).trans_le (Hs.physical_norm_le _ _)
  have hp := Fourier.GraphTrace.planar (realModel 3 E) hf.continuous.measurable (realPull rotate 1 u)
  rw [← physical hf hΛ hb,LinearIsometry.norm_map] at hp
  refine ⟨ht,hp.1,(add_le_add (hv.trans ht) hp.2).trans ?_⟩
  rw [cost,add_mul,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right Fourier.GraphTrace.fourCost_pos.le (le_add_of_nonneg_right hΛ))
    (norm_nonneg _))

end Curvature.Alignment.GraphTrace
