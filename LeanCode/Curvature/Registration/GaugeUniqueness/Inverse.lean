import Curvature.Registration.GaugeUniqueness.Jet
import Curvature.Registration.Gauge.Buffer

/-!
# Common inverse near the entire cap

A single inverse is chosen for every harmonic chart on an open set
containing the compact cap. The inverse first jet is the identity there,
and its second jet is the negative of that of the corresponding chart.

See `st:registration:gauge-uniqueness`.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


abbrev Map := OpenPartialHomeomorph X X

structure Harmonic (O : Set X) (b r : ℝ) (g : Field) (A : Prop) (e : Map) : Prop
    extends Coordinates O b r g A e.source e where
  inv : ContDiffOn ℝ ∞ e.symm e.target

variable {O U : Set X} {g h : Field} {A : Prop} {b r : ℝ} {e d : Map} {x : X}

theorem Datum.harmonic (p : Datum O b r g) (hr : 0 < r) (ha : A → Clock O g) :
    ∃ e, Harmonic O b r g A e := by
  obtain ⟨U,Z,hz⟩ := p.coordinates hr ha
  have hi : InjOn Z (cap b r) := by
    intro x hx y hy he
    rw [hz.on_cap hx,hz.on_cap hy] at he
    have hs : spacePart x = spacePart y := by simpa using congrArg spacePart he
    exact (point_spacePart x).symm.trans (by rw [hx.1,hs,← hy.1]; exact point_spacePart y)
  obtain ⟨e,he,hc,hs,hf,hi'⟩ := compact_inverse hz.openSet (cap_compact _ _) hz.contains
    hz.smooth hi (fun x hx => by rw [hz.deriv_cap hx]; exact Function.injective_id)
  refine ⟨e,⟨⟨e.open_source,hc,hs.trans hz.subset,?_,?_,?_,?_⟩,hi'⟩⟩
  · rwa [he]
  · intro x hx i
    rw [he]
    exact hz.waves x (hs hx) i
  · intro y hy
    rw [he]
    exact hz.initial y (hs hy)
  · intro hA x hx
    rw [he]
    exact hz.clock hA x (hs hx)

namespace Harmonic

variable (p : Harmonic O b r g A e)
include p

theorem image_cap (hx : x ∈ cap b r) : e x ∈ cap 0 r := by
  rw [p.on_cap hx]
  exact cap_point.mpr (by simpa only [mem_closedBall,dist_zero_right] using hx.2)

theorem inv_middle {y : Domain 3} (hy : point b y ∈ e.source) :
    e.symm (point 0 y) = point b y := by
  rw [← (p.initial y hy).1,e.left_inv hy]

theorem target : cap 0 r ⊆ e.target := by
  rw [cap_image]
  rintro _ ⟨y,hy,rfl⟩
  have hv := p.contains (cap_point.mpr hy)
  rw [← (p.initial y hv).1]
  exact e.map_source hv

theorem inv_cap (hx : x ∈ cap 0 r) : e.symm x = point b (spacePart x) := by
  rw [cap_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [spacePart_point]
  exact p.inv_middle (p.contains (cap_point.mpr hy))

theorem inv_mem (hx : x ∈ cap 0 r) : e.symm x ∈ cap b r := by
  rw [p.inv_cap hx]
  exact cap_point.mpr (by simpa only [mem_closedBall,dist_zero_right] using hx.2)

theorem forward_inverse (hx : x ∈ e.target) :
    (fderiv ℝ e (e.symm x)).comp (fderiv ℝ e.symm x) = ContinuousLinearMap.id ℝ X := by
  have hv := ((p.inv.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp))
  have hz := ((p.smooth.contDiffAt (e.open_source.mem_nhds (e.map_target hx))).differentiableAt
    (by simp))
  exact (hz.hasFDerivAt.comp x hv.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq ((e.open_target.eventually_mem hx).mono
      (fun _ hy => e.right_inv hy)))

theorem inverse_forward (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ X := by
  have hv := (p.smooth.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hz := (p.inv.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  exact (hz.hasFDerivAt.comp x hv.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq ((e.open_source.eventually_mem hx).mono
      (fun _ hy => e.left_inv hy)))

theorem inv_deriv (hx : x ∈ cap 0 r) :
    fderiv ℝ e.symm x = ContinuousLinearMap.id ℝ X := by
  have he := p.forward_inverse (p.target hx)
  rw [p.deriv_cap (p.inv_mem hx),ContinuousLinearMap.id_comp] at he
  exact he

theorem inv_second (hx : x ∈ cap 0 r) (u v : X) :
    fderiv ℝ (fderiv ℝ e.symm) x u v =
      -fderiv ℝ (fderiv ℝ e) (e.symm x) u v := by
  have hn := e.open_target.mem_nhds (p.target hx)
  have hn' := e.open_source.mem_nhds (p.contains (p.inv_mem hx))
  have ha := ((p.inv.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hb := (((p.inv.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).contDiffAt
    hn).differentiableAt (by simp)).hasFDerivAt
  have hc := (((p.smooth.fderiv_of_isOpen e.open_source (m := ∞) (by simp)).contDiffAt
    hn').differentiableAt (by simp)).hasFDerivAt
  have he : (fun y => fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y v)) =ᶠ[𝓝 x] fun _ => v :=
    (e.open_target.eventually_mem (p.target hx)).mono fun _ hy =>
      DFunLike.congr_fun (p.forward_inverse hy) v
  have hd : fderiv ℝ e (e.symm x) (fderiv ℝ (fderiv ℝ e.symm) x u v) +
      fderiv ℝ (fderiv ℝ e) (e.symm x) (fderiv ℝ e.symm x u) (fderiv ℝ e.symm x v) = 0 :=
    DFunLike.congr_fun (((hc.comp x ha).clm_apply (Chart.hasFDerivAt_eval hb v)).unique
      ((hasFDerivAt_const (𝕜 := ℝ) v x).congr_of_eventuallyEq he)) u
  rw [p.deriv_cap (p.inv_mem hx),p.inv_deriv hx] at hd
  exact eq_neg_of_add_eq_zero_left hd

theorem past (hr : 0 < r) :
    ∃ W, IsOpen W ∧ cap 0 r ⊆ W ∧ ∀ x ∈ W, x 0 < 0 → e.symm x 0 < b := by
  obtain ⟨T,R,hT,hR,hb⟩ := cylinder_buffer hr e.open_source p.contains
  exact past_buffer hr hR e.open_target p.target p.inv
    (fun y hy _ => p.inv_middle (hb b (by constructor <;> linarith) y (ball_subset_closedBall hy)))
    (fun _ hx => p.inv_deriv hx)

end Harmonic
end Curvature.Registration.Gauge
