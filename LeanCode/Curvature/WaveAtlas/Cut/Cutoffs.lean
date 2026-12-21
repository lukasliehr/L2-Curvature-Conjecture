import Curvature.WaveAtlas.Input
import Curvature.Calculus.LocalCutoffs

/-!
# Canonical geometric fill cutoffs

The end cutoff is radial and identically zero through R+r/8.
The core cutoff has compact support strictly within the original
chart. All choices for `st:fd203-3:cut` precede the initial data.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas.Layout

open Harmonic (X)
open LocalCutoffs (cutoff radial vanish)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R : ℝ} {N : ℕ} (L : Layout Y r R N)

def cutoffs : Cutoffs L := by
  let f : L.Patches → X → ℝ := fun i => Option.elim i (1 - cutoff (R+r/8) (R+r/4))
    (fun _ => cutoff (7*r/4) (2*r))
  have hr := L.r_mem.1
  have hR := L.R_ge
  have he := radial (V := X) (by linarith : 0 < R+r/8) (by linarith : R+r/8 < R+r/4)
  have hc := radial (V := X) (by linarith : 0 < 7*r/4) (by linarith : 7*r/4 < 2*r)
  refine ⟨f,?_,?_,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact contDiff_const.sub he.1
    | some _ => exact hc.1
  · intro i x
    cases i with
    | none =>
      obtain ⟨hl,hu⟩ := he.2.1 x
      exact ⟨sub_nonneg.mpr hu,sub_le_self 1 hl⟩
    | some _ => exact hc.2.1 x
  · intro i x hx
    cases i with
    | none =>
      change R+r/4 < ‖x‖ at hx
      change 1 - cutoff (R+r/8) (R+r/4) x = 1
      rw [vanish _ (by linarith) (by linarith),sub_zero]
    | some _ =>
      exact hc.2.2.1 (mem_closedBall_zero_iff.mpr (le_of_lt (show ‖x‖ < 7*r/4 from hx)))
  · intro j
    rw [Domains.D,ball_eq]
    exact ⟨hc.2.2.2.2.2,hc.2.2.2.1.trans hc.2.2.2.2.1⟩
  · intro x y h
    change 1 - cutoff (R+r/8) (R+r/4) x = 1 - cutoff (R+r/8) (R+r/4) y
    rw [cutoff,cutoff,h]
  · intro x hx
    have hh : cutoff (R+r/8) (R+r/4) x = 1 := he.2.2.1 (mem_closedBall_zero_iff.mpr hx)
    change 1 - cutoff (R+r/8) (R+r/4) x = 0
    rw [hh,sub_self]

theorem cutoffs_uniform {x : X} (hx : R+2 < ‖x‖) : L.cutoffs.χ none x = 1 :=
  L.cutoffs.one none x (show R+r/4 < ‖x‖ by linarith [L.r_mem.2])

end Curvature.WaveAtlas.Layout
