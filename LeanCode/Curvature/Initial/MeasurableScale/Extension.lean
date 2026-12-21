import Curvature.Initial.MeasurableScale.Basic

/-!
# Classical jets given by a local extension

In `st:fm061-1:measurable-scale`, only germs of smooth extensions
are needed at the two caps. Each ordered derivative agrees with the
intrinsic within-strip convention of `Data`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.MeasurableScale
open Parabolic.Graph (Label)
open Continuity (box box_unique)
open Sobolev (directional)
open Parabolic.Continuation.Weight (power)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {p v : Label → E} {U : Set Label}

theorem extension_jet (hr : -2 < r) (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (he : EqOn p v (U ∩ box r)) (l : Word) :
    EqOn (jet r p l) (directional (l.map direction) v) (U ∩ box r) := by
  induction l with
  | nil => exact he
  | cons i l ih =>
    intro x hx
    have hc : ContDiffOn ℝ ∞ (directional (l.map direction) v) U := by
      clear ih
      induction (l.map direction) with
      | nil => exact hv
      | cons a t ht =>
        exact (ht.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const
    have ha : jet r p l =ᶠ[𝓝[box r] x] directional (l.map direction) v := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.1),self_mem_nhdsWithin]
        with z hz hz' using ih ⟨hz,hz'⟩
    dsimp only [jet,List.map_cons,directional]
    rw [ha.fderivWithin_eq_of_mem hx.2,
      fderivWithin_eq_fderiv (box_unique hr x hx.2)
        ((hc.contDiffAt (ho.mem_nhds hx.1)).differentiableAt (by simp))]

theorem Data.of_extensions (hr : -2 < r) (hr' : r ≤ 2)
    (ext : ∀ x ∈ box r, ∃ U : Set Label, ∃ v : Label → E,
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ v U ∧ EqOn p v (U ∩ box r))
    (decay : ∀ l : Word, ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ box r, ∀ U : Set Label, ∀ v : Label → E,
      IsOpen U → x ∈ U → ContDiffOn ℝ ∞ v U → EqOn p v (U ∩ box r) →
      ‖directional (l.map direction) v x‖ ≤ A * power (-2) x.2) : Data r p := by
  refine ⟨hr,hr',?_,?_⟩
  · intro x hx
    obtain ⟨U,v,ho,hx',hv,he⟩ := ext x hx
    have he' : p =ᶠ[𝓝[box r] x] v := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx'),self_mem_nhdsWithin]
        with z hz hz' using he ⟨hz,hz'⟩
    exact (hv.contDiffAt (ho.mem_nhds hx')).contDiffWithinAt.congr_of_eventuallyEq he' (he ⟨hx',hx⟩)
  · intro l
    obtain ⟨A,hA,hb⟩ := decay l
    refine ⟨A,hA,fun x hx => ?_⟩
    obtain ⟨U,v,ho,hx',hv,he⟩ := ext x hx
    rw [extension_jet hr ho hv he l (show x ∈ U ∩ box r from ⟨hx',hx⟩)]
    exact hb x hx U v ho hx' hv he

end Curvature.Initial.MeasurableScale
