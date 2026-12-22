import Curvature.Optical.Bootstrap.Joint.Operator.Basic
import Curvature.Optical.Bootstrap.Resolvent.Result

/-!
# Input norms for the joint linear operator

In step 4 of `st:fd112-2:mass`, either component is contractive
from the maximum norm on the product of the two L² spaces.
For the mixed Fourier sum both components are controlled by their sum.
The same input maps act on the two spaces.
-/

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Response

open Sharp (Cutoff slab)
open Resolvent (Slab mixed)
open Integrated (term coeffCost)

variable {s b : ℝ} {C : Cutoff} {V W E : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 400000

structure InputBounds (C : Cutoff) (P : System s →L[ℝ] Slab s W) (b : ℝ) : Prop where
  bound : ‖P‖ ≤ b
  fourier : ∀ y, mixed C s (P y) ≤ ENNReal.ofReal b * size C y

def left (s : ℝ) : System s →L[ℝ] Slab s One := ContinuousLinearMap.fst ℝ _ _
def right (s : ℝ) : System s →L[ℝ] Slab s ℝ := ContinuousLinearMap.snd ℝ _ _

theorem left_bounds (C : Cutoff) (s : ℝ) : InputBounds C (left s) 1 :=
  ⟨ContinuousLinearMap.norm_fst_le ℝ _ _,fun y => by
    rw [ENNReal.ofReal_one,one_mul]
    exact le_self_add⟩

theorem right_bounds (C : Cutoff) (s : ℝ) : InputBounds C (right s) 1 :=
  ⟨ContinuousLinearMap.norm_snd_le ℝ _ _,fun y => by
    rw [ENNReal.ofReal_one,one_mul]
    exact le_add_self⟩

theorem left_map {T : Slab s One →L[ℝ] Slab s W} (hT : Resolvent.Bounded C s b T) :
    InputBounds C (T.comp (left s)) b := by
  refine ⟨(T.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (left_bounds C s).bound).trans hT.bound),fun y => ?_⟩
  exact (hT.fourier y.1).trans (mul_le_mul_right le_self_add _)

theorem right_map {T : Slab s ℝ →L[ℝ] Slab s W} (hT : Resolvent.Bounded C s b T) :
    InputBounds C (T.comp (right s)) b := by
  refine ⟨(T.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (right_bounds C s).bound).trans hT.bound),fun y => ?_⟩
  exact (hT.fourier y.2).trans (mul_le_mul_right le_add_self _)

variable {P : System s →L[ℝ] Slab s W}
    (D : V →L[ℝ] W →L[ℝ] E) (v : PlaneEvent → V)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem term_add (P : System s →L[ℝ] Slab s W) (x y : System s) :
    term D v (P (x+y)) =ᵐ[slab s] term D v (P x) + term D v (P y) := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (P x) (P y)] with z hz
  simp only [term,hz,Pi.add_apply,map_add]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem term_smul (P : System s →L[ℝ] Slab s W) (c : ℝ) (x : System s) :
    term D v (P (c • x)) =ᵐ[slab s] c • term D v (P x) := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (P x)] with z hz
  simp only [term,hz,Pi.smul_apply,map_smul]

theorem InputBounds.norm (hp : InputBounds C P b) (y : System s) :
    eLpNorm (P y) 2 (slab s) ≤ ENNReal.ofReal b * ‖y‖ₑ := by
  rw [← Lp.enorm_def,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul
    ((norm_nonneg P).trans hp.bound)]
  exact ENNReal.ofReal_le_ofReal (P.le_of_opNorm_le hp.bound y)

def termCost (b : ℝ) := max ‖D‖ |coeffCost D| * |b|

theorem termCost_nonneg (b : ℝ) : 0 ≤ termCost D b := by unfold termCost; positivity

theorem term_bound {m : ℝ} {a x w y : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal (max ‖D‖ |coeffCost D|))
    (hx : x ≤ ENNReal.ofReal m) (hw : w ≤ ENNReal.ofReal b * y) :
    a*x*w ≤ ENNReal.ofReal (termCost D b) * ENNReal.ofReal m * y := by
  refine (mul_le_mul' (mul_le_mul' ha hx) (hw.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self b)) _))).trans_eq ?_
  rw [termCost,ENNReal.ofReal_mul (by positivity)]
  ac_rfl

end Curvature.Optical.Bootstrap.Joint.Response
