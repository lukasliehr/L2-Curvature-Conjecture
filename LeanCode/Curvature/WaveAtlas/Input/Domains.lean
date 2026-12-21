import Curvature.WaveAtlas.Atlas.Layout

/-!
# Four spatial domains of a filled patch

Definition `st:fd203-3:input`. Use a special index for the end,
and one index for each distinct original core. The radius margins
are in the unchanged initial-label coordinates.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.WaveAtlas.Domains

open Weighted (X Region exterior)

variable {ι : Type*}

def D (r R : ℝ) : Option ι → Region
  | none => exterior R
  | some _ => Weighted.ball (2*r)

def O (r R : ℝ) : Option ι → Region
  | none => exterior (R+r/4)
  | some _ => Weighted.ball (7*r/4)

def Ω (r R : ℝ) : Option ι → Region
  | none => exterior (R+r/2)
  | some _ => Weighted.ball (13*r/8)

def F (r R : ℝ) : Option ι → Region
  | none => exterior (R+r)
  | some _ => Weighted.ball (5*r/4)

variable {r : ℝ} (hr : 0 < r) (R : ℝ) (i : Option ι) {x z : X}

include hr

theorem O_sub : (O r R i : Set X) ⊆ D r R i := by
  cases i with
  | none => exact fun _ hx => lt_trans (show R < R+r/4 by linarith) hx
  | some i => exact fun _ hx => lt_trans hx (show 7*r/4 < 2*r by linarith)

theorem Ω_sub : (Ω r R i : Set X) ⊆ O r R i := by
  cases i with
  | none => exact fun _ hx => lt_trans (show R+r/4 < R+r/2 by linarith) hx
  | some i => exact fun _ hx => lt_trans hx (show 13*r/8 < 7*r/4 by linarith)

theorem margin_large (hx : x ∈ closure (F r R i : Set X)) (hz : ‖z-x‖ < 3*r/8) :
    z ∈ Ω r R i := by
  cases i with
  | none =>
    have hh : R+r ≤ ‖x‖ := closure_minimal
      (show (F r R (none : Option ι) : Set X) ⊆ {y | R+r ≤ ‖y‖} from fun y h => (show R+r < ‖y‖ from h).le)
      (isClosed_le continuous_const continuous_norm) hx
    change R+r/2 < ‖z‖
    have hu := norm_sub_norm_le x z
    rw [norm_sub_rev] at hu
    linarith
  | some i =>
    have hh : ‖x‖ ≤ 5*r/4 := closure_minimal
      (show (F r R (some i) : Set X) ⊆ {y | ‖y‖ ≤ 5*r/4} from fun y h => (show ‖y‖ < 5*r/4 from h).le)
      (isClosed_le continuous_norm continuous_const) hx
    change ‖z‖ < 13*r/8
    linarith [norm_sub_norm_le z x]

theorem margin (hx : x ∈ closure (F r R i : Set X)) (hz : ‖z-x‖ ≤ r/32) :
    z ∈ Ω r R i := margin_large hr R i hx (by linarith)

theorem F_sub : closure (F r R i : Set X) ⊆ Ω r R i :=
  fun _ hx => margin hr R i hx (by rw [sub_self,norm_zero]; linarith)

theorem F_sub_D : closure (F r R i : Set X) ⊆ D r R i :=
  (F_sub hr R i).trans ((Ω_sub hr R i).trans (O_sub hr R i))

theorem eroded (h : ‖z - x‖ ≤ r/8) (hx : x ∈ Ω r R i) : z ∈ O r R i := by
  cases i with
  | none =>
    change R+r/2 < ‖x‖ at hx
    change R+r/4 < ‖z‖
    have hu := norm_sub_norm_le x z
    rw [norm_sub_rev] at hu
    linarith
  | some i =>
    change ‖x‖ < 13*r/8 at hx
    change ‖z‖ < 7*r/4
    linarith [norm_sub_norm_le z x]

end Curvature.WaveAtlas.Domains
