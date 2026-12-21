import Curvature.Einstein.EndWaves.Transfer.Window

/-!
# Differentiating the first-order state equation

For Lemma 27.40 one can differentiate the symmetric equation directly.
The coefficient of Uₜ then also contributes a derivative, and the
undifferentiated Uₜ is estimated by the solved state equation. This
leaves only the same cubic and first-derivative terms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis)
open Iteration (Domain spatial)
open Reduction (State E Op A₀ A)

def variation (z q : E) (U V D : State) (Y : StateEquation.Gradient) : State :=
  (StateEquation.T z U D + (StateEquation.T z D U + fderiv ℝ StateEquation.T z q U U)) -
    fderiv ℝ A₀ z q V - ∑ j : Fin 3, fderiv ℝ (fun w => A w j) z q (Y j)

namespace Window

variable {Λ L T t : ℝ} {g : X → Sym 4} (h : Window Λ L T g)
local notation "I" => Icc (-T) T
include h

theorem gradient_eq (ht : t ∈ I) (x : Domain) :
    StateEquation.gradient (StateEquation.state g) (point t x) = gradient g t x := by
  apply PiLp.ext
  intro i
  exact slice_space (((StateEquation.state_smooth h.domain h.smooth).contDiffAt
    (h.domain.mem_nhds (h.slab t ht x))).differentiableAt (by simp)) i

theorem equation (ht : t ∈ I) (x : Domain) :
    let z := metricRow g t x
    let U := stateRow g t x
    let V := velocity g t x
    let D := gradient g t x
    A₀ z V + (∑ j, A z j (D j)) = StateEquation.T z U U ∧
    V = StateEquation.P z D + StateEquation.Q z U U ∧
    ‖V‖ ≤ StateEquation.C₁ Λ * (‖D‖ + ‖U‖^2) := by
  have he := StateEquation.state_equation h.elliptic h.domain h.smooth h.values h.reduced
    (h.slab t ht x)
  dsimp only at he
  rw [h.gradient_eq ht] at he
  exact he

theorem component_smooth (ht : t ∈ I) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x => gradient g t x j) :=
  ((h.state_smooth ht).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
    (contDiff_const (c := axis j))

theorem exchange (ht : t ∈ I) (i j : Fin 3) (x : Domain) :
    fderiv ℝ (fun y => gradient g t y j) x (axis i) =
      fderiv ℝ (fun y => gradient g t y i) x (axis j) := by
  have hd := ((h.state_smooth ht).fderiv_right
    (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).differentiable (by simp) x
  have he (a b : Fin 3) :
      fderiv ℝ (fun y => gradient g t y b) x (axis a) =
        fderiv ℝ (fderiv ℝ (stateRow g t)) x (axis a) (axis b) :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval hd.hasFDerivAt (axis b)).fderiv _
  rw [he,he]
  exact (h.state_smooth ht).contDiffAt.isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) _ _

theorem coefficient_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E → F} (hb : ContDiffOn ℝ ∞ B Reduction.domain)
    (ht : t ∈ I) (x : Domain) :
    HasFDerivAt (fun y => B (metricRow g t y))
      ((fderiv ℝ B (metricRow g t x)).comp (fderiv ℝ (metricRow g t) x)) x := by
  have hm : metricRow g t x ∈ Reduction.domain := (Filled.region h.elliptic).subset
    (h.values_at ht x)
  exact ((hb.contDiffAt (Reduction.domain_open.mem_nhds hm)).differentiableAt
    (by simp)).hasFDerivAt.comp x ((h.metric_smooth ht).differentiable (by simp) x).hasFDerivAt

theorem differentiate (ht : t ∈ I) (x : Domain) (i : Fin 3) :
    let z := metricRow g t x
    let U := stateRow g t x
    let Y := gradient g t x
    A₀ z (fderiv ℝ (velocity g t) x (axis i)) +
      (∑ j : Fin 3, A z j (fderiv ℝ (fun y => gradient g t y i) x (axis j))) =
        variation z (Reduction.row i.succ U) U (velocity g t x) (Y i) Y := by
  intro z U Y
  let V := velocity g t
  let H := stateRow g t
  let D (j : Fin 3) (y : Domain) := gradient g t y j
  let E₀ := fun y => A₀ (metricRow g t y) (V y)
  let E₁ := fun (j : Fin 3) y => A (metricRow g t y) j (D j y)
  let R := fun y => StateEquation.T (metricRow g t y) (H y) (H y)
  have heq : (fun y => E₀ y + ∑ j, E₁ j y) = R := funext fun y => (h.equation ht y).1
  have hd := (h.state_smooth ht).differentiable (by simp) x
  have h₀ := (h.coefficient_diff Reduction.A₀_smooth ht x).clm_apply
    ((h.velocity_smooth ht).differentiable (by simp) x).hasFDerivAt
  have h₁ (j : Fin 3) := (h.coefficient_diff (Reduction.A_smooth j) ht x).clm_apply
    ((h.component_smooth ht j).differentiable (by simp) x).hasFDerivAt
  have h₂ := ((h.coefficient_diff StateEquation.T_smooth ht x).clm_apply
    hd.hasFDerivAt).clm_apply hd.hasFDerivAt
  have hs : ∀ j ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ (E₁ j) x :=
    fun j _ => (h₁ j).differentiableAt
  have h' := DFunLike.congr_fun (congrArg (fun F => fderiv ℝ F x) heq) (axis i)
  dsimp only [E₀,R,V,H] at h'
  rw [fderiv_fun_add h₀.differentiableAt (DifferentiableAt.fun_sum hs),
    fderiv_fun_sum hs,add_apply,sum_apply,h₀.fderiv,h₂.fderiv] at h'
  simp only [E₁,D,fun j => (h₁ j).fderiv,ContinuousLinearMap.comp_apply,add_apply,
    ContinuousLinearMap.flip_apply, h.metric_space ht, h.exchange ht i, Finset.sum_add_distrib] at h'
  unfold variation
  change _ = _ - _ - _
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  exact (show _ = _ from by
    refine Eq.trans ?_ h'
    abel)

end Window
end Curvature.Einstein.EndWaves.Transfer
