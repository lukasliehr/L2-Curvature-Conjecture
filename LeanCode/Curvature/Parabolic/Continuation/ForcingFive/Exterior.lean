import Curvature.Parabolic.Continuation.ForcingFive.Coefficient

/-!
# The scalar output in the exterior

In a weight-zero term of `st:strip:forcing-five`, a nonempty
coefficient word differentiates at least once in a horizontal
coordinate or in height. On the open exterior such a derivative
vanishes, since there the scalar output depends only on slope.
-/

open Filter Set
open scoped ContDiff Topology Real
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Expansion (Letter)
open Graph (Plane Field)
open Graph.Coefficient (Source direction)
open Sobolev (directional axis)

theorem outerSource_smooth : ContDiff ℝ ∞ outerSource :=
  ((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
    (fun _ => by dsimp; positivity)).sub contDiff_const

theorem outerSource_le (p : Plane) : |outerSource p| ≤ ‖p‖ := by
  have he := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖p‖^2)
  have hn := Real.sqrt_nonneg (1 + ‖p‖^2)
  unfold outerSource
  have hs : 1 ≤ √(1+‖p‖^2) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  nlinarith [norm_nonneg p]

theorem other_dir {i : Letter} (hi : ¬ i.isP) : direction i.dir = 0 := by
  apply PiLp.ext
  intro j
  rw [Graph.Coefficient.direction_apply]
  cases i with
  | y => rfl
  | z =>
    change axis (0 : Fin 3) j.succ = 0
    simp [axis]
  | p => exact (hi trivial).elim

variable {R lo hi : ℝ} {g k : Field} (h : Data R lo hi g k)
include h

theorem scalar_exterior {w : Source} (hw : R < ‖w.2.1‖) :
    fields g k none =ᶠ[𝓝 w] outerSource ∘ direction := by
  have hc : Continuous (fun z : Source => ‖z.2.1‖) := (continuous_fst.comp continuous_snd).norm
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hw)] with z hz
  exact (exterior_horizontal h z.1 (z.2.2 0) (direction z) hz).2

theorem scalar_bound (l : List Letter) (hl : ∀ i ∈ l, ¬i.isP) (s : ℝ)
    {x : Plane} (hx : R < ‖x‖) (z : ℝ) (p : Plane) :
    |directional (l.map Letter.dir) (fields g k none) (pack s x z p)| ≤ ‖p‖ := by
  have he := scalar_exterior h (w := pack s x z p) hx
  rw [(Sobolev.directional_congr he _).eq_of_nhds,
    Graph.Coefficient.directional_pre direction outerSource_smooth,Function.comp_apply,packed_slope]
  cases l with
  | nil => exact outerSource_le _
  | cons i l =>
    rw [Graph.Coefficient.directional_zero _ (by
      simp only [List.map_cons,other_dir (hl i List.mem_cons_self),List.mem_cons,true_or]),
      Pi.zero_apply,abs_zero]
    exact norm_nonneg _

end Curvature.Parabolic.Continuation.ForcingFive
