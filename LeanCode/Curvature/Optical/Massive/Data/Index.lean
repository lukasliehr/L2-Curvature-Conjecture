import Curvature.Optical.Hodge.Analysis.Connection
import Curvature.Heat.Parameter

/-!
# Time modes and trace-free two-tensors

For `st:ff110-1:data` the bulk mode takes a Lebesgue norm while the
uniform mode retains every specified time, including the two caps.
In a two-dimensional orthonormal frame one rank-two word is one
ordered matrix entry. The trace-free projection is real and has the
same formula on the complexification.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp.Frame (Word)
open Heat.Parameter (Time)

inductive Mode where
  | two
  | sup
  deriving DecidableEq

def T {s : ℝ} (q : Mode) (f : Time s → ℝ≥0∞) : ℝ≥0∞ :=
  match q with
  | .two => eLpNorm f 2 (Hodge.intervalMeasure s)
  | .sup => ⨆ t, f t

theorem T_two {s : ℝ} (f : Time s → ℝ≥0∞) : T .two f = eLpNorm f 2 (Hodge.intervalMeasure s) :=
  rfl

theorem T_sup {s : ℝ} (f : Time s → ℝ≥0∞) : T .sup f = ⨆ t, f t := rfl

variable (𝕜 : Type*) [RCLike 𝕜]

def stf : Submodule 𝕜 (Hodge.Components 𝕜 2) where
  carrier := {u | (∀ i j, u ![i,j] = u ![j,i]) ∧ (∑ i, u ![i,i]) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨fun i j => by rw [PiLp.add_apply,PiLp.add_apply,hu i j,hv i j],
      by simp only [PiLp.add_apply,Finset.sum_add_distrib,hu',hv',add_zero]⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨fun i j => by rw [PiLp.smul_apply,PiLp.smul_apply,hu i j],
      by simp only [PiLp.smul_apply,← Finset.smul_sum,hu',smul_zero]⟩

theorem stf_iff (u : Hodge.Components 𝕜 2) :
    u ∈ stf 𝕜 ↔ (∀ i j, u ![i,j] = u ![j,i]) ∧ (∑ i, u ![i,i]) = 0 := Iff.rfl

private def projected (u : Hodge.Components 𝕜 2) (w : Word 2) :=
  (u ![w 0,w 1] + u ![w 1,w 0] - (if w 0 = w 1 then ∑ a, u ![a,a] else 0)) / 2

def stfProject : Hodge.Components 𝕜 2 →L[𝕜] Hodge.Components 𝕜 2 :=
  LinearMap.toContinuousLinearMap {
    toFun u := (WithLp.toLp 2 (projected 𝕜 u) : Hodge.Components 𝕜 2)
    map_add' u v := by
      apply PiLp.ext
      intro w
      change projected 𝕜 (u+v) w = projected 𝕜 u w + projected 𝕜 v w
      simp only [projected,PiLp.add_apply,Finset.sum_add_distrib]
      split <;> ring
    map_smul' c u := by
      apply PiLp.ext
      intro w
      change projected 𝕜 (c • u) w = c * projected 𝕜 u w
      simp only [projected,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum]
      split <;> ring }

theorem stfProject_apply (u : Hodge.Components 𝕜 2) (i j : Fin 2) :
    stfProject 𝕜 u ![i,j] =
      (u ![i,j] + u ![j,i] - (if i = j then ∑ a, u ![a,a] else 0)) / 2 := rfl

theorem stfProject_mem (u : Hodge.Components 𝕜 2) : stfProject 𝕜 u ∈ stf 𝕜 := by
  refine ⟨fun i j => ?_,?_⟩
  · rw [stfProject_apply,stfProject_apply,add_comm]
    simp only [eq_comm (a := i)]
  simp only [Fin.sum_univ_two,stfProject_apply,if_true]
  ring

theorem stfProject_fixed {u : Hodge.Components 𝕜 2} (hu : u ∈ stf 𝕜) :
    stfProject 𝕜 u = u := by
  apply PiLp.ext
  intro w
  have he : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
  rw [he,stfProject_apply,hu.1 (w 1) (w 0),hu.2,ite_self,sub_zero]
  ring

end Curvature.Optical.Massive
