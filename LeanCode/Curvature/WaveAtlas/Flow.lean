import Curvature.WaveAtlas.Flow.Comparison

/-!
# Full normal maps and their differentials

Lemma 132.22 (`st:fd203-3:flow`). At a fixed wave point the
inverse time derivative is minus the spatial derivative acting
on the wave velocity. All bounds hold uniformly on the full
open time interval, with the original Euclidean spatial norm.
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Weighted (X)
open Einstein (point spacetime spacePart Sym)
open Einstein.CanonicalData (Field)
open Einstein.Iteration (openSlab isOpen_openSlab)
open Einstein.NormalFlow (W V gradient)

namespace Patch
open Flow
variable {Λ T J : ℝ} {Ω : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    (P : Patch Λ T J Ω h k G) {t : ℝ} {x y : X}

include P

theorem Y_column (ht : t ∈ Ioo (-T) T) (x : X) :
    fderiv ℝ P.Y (t,x) (1,0) = W G (t,P.Y (t,x)) := by
  have hd := ((P.Y_smooth.contDiffAt
    (P.flow_setting.open_box.mem_nhds (show (t,x) ∈ Einstein.NormalFlow.box T univ from
      ⟨ht,trivial⟩))).differentiableAt (by simp)).hasFDerivAt
  have H := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact H.unique (P.Y_derivative ht x)

theorem Y_space_column (ht : t ∈ Ioo (-T) T) (x v : X) :
    fderiv ℝ P.Y (t,x) (0,v) = fderiv ℝ (fun y => P.Y (t,y)) x v := by
  have hd := ((P.Y_smooth.contDiffAt
    (P.flow_setting.open_box.mem_nhds (show (t,x) ∈ Einstein.NormalFlow.box T univ from
      ⟨ht,trivial⟩))).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hd.comp x (hasFDerivAt_prodMk_right t x)).fderiv.symm v

theorem Xinv_derivative (ht : t ∈ Ioo (-T) T) (x : X) :
    HasDerivAt (fun s => P.Xinv (s,x))
      (-(fderiv ℝ (fun y => P.Xinv (t,y)) x (W G (t,x)))) t := by
  let D := fderiv ℝ P.Xinv (t,x)
  let a := P.Xinv (t,x)
  have he : P.Y (t,a) = x := P.Y_Xinv ht _
  have hd : HasFDerivAt P.Xinv D (t,x) := ((P.Xinv_smooth.contDiffAt
    (P.flow_setting.open_box.mem_nhds (show (t,x) ∈ Einstein.NormalFlow.box T univ from
      ⟨ht,trivial⟩))).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt P.Xinv D (t,P.Y (t,a)) := by rwa [he]
  have hy := (hasDerivAt_id' t).prodMk (P.Y_derivative ht a)
  have hh : HasDerivAt (fun _ => a) (D (1,W G (t,P.Y (t,a)))) t := by
    refine (hd'.comp_hasDerivAt t hy).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (P.Xinv_Y hr a).symm
  have hz : D (1,W G (t,x)) = 0 := by
    rw [he] at hh
    exact hh.unique (hasDerivAt_const t a)
  have hw : D (1,0) = -(fderiv ℝ (fun y => P.Xinv (t,y)) x (W G (t,x))) := by
    rw [← add_eq_zero_iff_eq_neg]
    have hv := DFunLike.congr_fun (hd.comp x (hasFDerivAt_prodMk_right t x)).fderiv (W G (t,x))
    change fderiv ℝ (fun y => P.Xinv (t,y)) x (W G (t,x)) = D (0,W G (t,x)) at hv
    rw [hv,← map_add]
    simpa using hz
  rw [← hw]
  have H := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact H

theorem Xinv_velocity (ht : t ∈ Ioo (-T) T) (x : X) :
    ‖deriv (fun s => P.Xinv (s,x)) t‖ ≤ E Λ T J * c Λ := by
  rw [(P.Xinv_derivative ht x).deriv,norm_neg]
  exact ((fderiv ℝ (fun y => P.Xinv (t,y)) x).le_opNorm _).trans
    (mul_le_mul (P.Xinv_spatial ht x) (P.flow_setting.W_speed ⟨ht,trivial⟩)
      (norm_nonneg _) (Real.exp_pos _).le)

theorem bounds (ht : t ∈ Ioo (-T) T) (x : X) :
    ‖P.Y (t,x) - x‖ ≤ c Λ * |t| ∧ ‖P.Xinv (t,x) - x‖ ≤ c Λ * |t| ∧
    ‖deriv (fun s => P.Y (s,x)) t‖ ≤ c Λ ∧
    ‖deriv (fun s => P.Xinv (s,x)) t‖ ≤ E Λ T J * c Λ ∧
    ‖fderiv ℝ (fun y => P.Y (t,y)) x‖ ≤ E Λ T J ∧
    ‖fderiv ℝ (fun y => P.Xinv (t,y)) x‖ ≤ E Λ T J :=
  ⟨P.Y_displacement ht x,P.Xinv_displacement ht x,P.Y_velocity ht x,P.Xinv_velocity ht x,
    P.Y_spatial ht x,P.Xinv_spatial ht x⟩

end Patch
end Curvature.WaveAtlas
