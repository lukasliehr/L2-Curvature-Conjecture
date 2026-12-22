import Curvature.Optical.Hodge.Operators.Rotation
import Curvature.Optical.Hodge.Operators.Core

/-!
# The massive trace-free operator

For `st:hodge:operators`, the first slot of a gradient indexes the
derivative direction. The two contractions are divergence and the
negative orthogonal projection of the covector gradient. Thus the
off-diagonal entries have the required signs and the whole matrix has
the factor √2.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev (Gradient)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 500000

def div₂ : Gradient 2 W₂ →L[ℂ] Covector :=
  LinearMap.toContinuousLinearMap {
    toFun g := WithLp.toLp 2 fun j => ∑ i, (g i).ofLp.1.val ![i,j]
    map_add' g h := by
      apply PiLp.ext
      intro j
      simp only [PiLp.add_apply,WithLp.ofLp_add,Prod.fst_add,Submodule.coe_add,
        Finset.sum_add_distrib]
    map_smul' c g := by
      apply PiLp.ext
      intro j
      simp only [PiLp.smul_apply,WithLp.ofLp_smul,Prod.smul_fst,Submodule.coe_smul,
        Finset.smul_sum,RingHom.id_apply] }

theorem div₂_apply (g : Gradient 2 W₂) (j : Fin 2) :
    div₂ g j = ∑ i, (g i).ofLp.1.val ![i,j] := rfl

def covectorRows : Gradient 2 W₂ →L[ℂ] Hodge.Components ℂ 2 :=
  LinearMap.toContinuousLinearMap {
    toFun g := WithLp.toLp 2 fun w => (g (w 0)).ofLp.2 (w 1)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem covectorRows_apply (g : Gradient 2 W₂) (i j : Fin 2) :
    covectorRows g ![i,j] = (g i).ofLp.2 j := rfl

def div₂Star : Gradient 2 W₂ →L[ℂ] stf ℂ :=
  -((stfProject ℂ).codRestrict (stf ℂ) (stfProject_mem ℂ)).comp covectorRows

theorem div₂Star_val (g : Gradient 2 W₂) :
    (div₂Star g).val = -stfProject ℂ (covectorRows g) := rfl

theorem div₂Star_apply (g : Gradient 2 W₂) (i j : Fin 2) :
    (div₂Star g).val ![i,j] =
      -(((g i).ofLp.2 j + (g j).ofLp.2 i - (if i = j then ∑ a, (g a).ofLp.2 a else 0)) / 2) :=
  rfl

def contract₂ : Gradient 2 W₂ →L[ℂ] W₂ :=
  LinearMap.toContinuousLinearMap {
    toFun g := (√2 : ℝ) • (WithLp.toLp 2 (div₂Star g, div₂ g) : W₂)
    map_add' g h := by
      simp only [map_add,← smul_add,← WithLp.toLp_add]
      rfl
    map_smul' c g := by
      simp only [map_smul,RingHom.id_apply,← WithLp.toLp_smul]
      rw [smul_comm c]
      rfl }

theorem contract₂_apply (g : Gradient 2 W₂) :
    contract₂ g = (√2 : ℝ) • (WithLp.toLp 2 (div₂Star g, div₂ g) : W₂) := rfl

def block₂ : Block W₂ := ⟨rotation₂,contract₂⟩

variable (L : Coordinates)

theorem block₂_expr_rows (u : X → W₂) (x : X) :
    block₂.expr L u x = (√2 : ℝ) • (WithLp.toLp 2
      (div₂Star (block₂.grad L u x),div₂ (block₂.grad L u x)) : W₂) := rfl

theorem pair₂ (u v : W₂) :
    ⟪v,u⟫_ℂ = (∑ i, ∑ j, u.ofLp.1.val ![i,j] * conj (v.ofLp.1.val ![i,j])) +
      ∑ i, u.ofLp.2 i * conj (v.ofLp.2 i) := by
  rw [WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (inner_two ℂ v.ofLp.1.val u.ofLp.1.val) (by
    simp only [PiLp.inner_apply,RCLike.inner_apply])

theorem area_pair₂ (u v : Area L W₂) :
    ⟪v,u⟫_ℂ = ∫ x, ((∑ i, ∑ j, (u x).ofLp.1.val ![i,j] * conj ((v x).ofLp.1.val ![i,j])) +
      ∑ i, (u x).ofLp.2 i * conj ((v x).ofLp.2 i)) ∂L.area := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => pair₂ (u x) (v x))

end Curvature.Optical.Massive
