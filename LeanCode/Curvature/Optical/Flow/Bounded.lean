import Curvature.Optical.Flow.Bounded.Extension
import Curvature.Optical.Flow.Bounded.Reach
import Curvature.Optical.Flow.Maximality
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Bounded flow on a time slab

Lemma `st:fm119-1:bounded-flow`. A single jointly smooth open
representative covers both time parameters, including the endpoints.
The solution and uniqueness clauses use the original field on the
closed slab. Swapping the two time arguments gives the inverse
diffeomorphism for each slice.
-/

open Filter Set Manifold Curvature.Parabolic
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure BoundedFlow (r s K : ℝ) (H : ℝ × E → E) (Z : ℝ × ℝ × E → E) : Prop where
  smooth : ∃ U, IsOpen U ∧ Icc r s ×ˢ (Icc r s ×ˢ (univ : Set E)) ⊆ U ∧
    ContDiffOn ℝ ∞ Z U
  solution : ∀ u ∈ Icc r s, ∀ a, Solution (Slab.side (Icc r s) E) H (Icc r s)
    (fun t => Z (t,u,a))
  initial : ∀ u ∈ Icc r s, ∀ a, Z (u,u,a) = a
  unique : ∀ u ∈ Icc r s, ∀ a w, Solution (Slab.side (Icc r s) E) H (Icc r s) w →
    w u = a → EqOn (fun t => Z (t,u,a)) w (Icc r s)
  bound : ∀ u ∈ Icc r s, ∀ a, ∀ t ∈ Icc r s, ‖Z (t,u,a) - a‖ ≤ K * |t-u|

variable {r s K u t : ℝ} {H : ℝ × E → E} {Z : ℝ × ℝ × E → E}

namespace BoundedFlow

variable (h : BoundedFlow r s K H Z)

include h in
theorem inverse (ht : t ∈ Icc r s) (hu : u ∈ Icc r s) (a : E) :
    Z (u,t,Z (t,u,a)) = a :=
  (h.unique t ht _ _ (h.solution u hu a) rfl hu).trans (h.initial u hu a)

include h in
theorem slice_smooth (ht : t ∈ Icc r s) (hu : u ∈ Icc r s) :
    ContDiff ℝ ∞ (fun a => Z (t,u,a)) := by
  obtain ⟨U,_,hm,hz⟩ := h.smooth
  exact contDiffOn_univ.mp (hz.comp (f := fun a => (t,u,a))
    (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
    (fun _ hx => hm ⟨ht,hu,hx⟩))

def diffeo (ht : t ∈ Icc r s) (hu : u ∈ Icc r s) : E ≃ₘ[ℝ] E where
  toFun a := Z (t,u,a)
  invFun a := Z (u,t,a)
  left_inv := h.inverse ht hu
  right_inv := h.inverse hu ht
  contMDiff_toFun := (h.slice_smooth ht hu).contMDiff
  contMDiff_invFun := (h.slice_smooth hu ht).contMDiff

theorem diffeo_apply (ht : t ∈ Icc r s) (hu : u ∈ Icc r s) (a : E) :
    h.diffeo ht hu a = Z (t,u,a) := rfl

theorem diffeo_symm_apply (ht : t ∈ Icc r s) (hu : u ∈ Icc r s) (a : E) :
    (h.diffeo ht hu).symm a = Z (u,t,a) := rfl

end BoundedFlow

/-- Smooth local extensions and a speed bound on the slab suffice.
The spatial space may be any finite-dimensional real normed space. -/
theorem bounded_flow [FiniteDimensional ℝ E] (hrs : r < s) (hh : Slab.Smooth (Icc r s) H)
    (hk : 0 ≤ K) (hb : ∀ t ∈ Icc r s, ∀ x, ‖H (t,x)‖ ≤ K) :
    ∃ Z : ℝ × ℝ × E → E, BoundedFlow r s K H Z := by
  obtain ⟨V,hv,he⟩ := hh.extend isClosed_Icc
  have hr := spatialRegular_of_smooth isOpen_univ hv.contDiffOn
  have hm (u : ℝ) (hu : u ∈ Icc r s) (a : E) : Icc r s ⊆ flowTime univ V u a :=
    BoundedFlow.reachable hv hk (fun t ht x => (congrArg norm
      (he (show (t,x) ∈ Slab.side (Icc r s) E from ⟨ht,trivial⟩))).trans_le (hb t ht x)) hu a
  have h₀ (u : ℝ) (a : E) : flow univ V (u,u,a) = a :=
    (flow_initial isOpen_univ hr le_top (mem_univ (u,a))).2
  have hsol (u : ℝ) (hu : u ∈ Icc r s) (a : E) :
      Solution (Slab.side (Icc r s) E) H (Icc r s) (trajectory univ V u a) := by
    have hz := (flow_solution isOpen_univ hr le_top (mem_univ (u,a))).restrict (hm u hu a)
      (nonempty_Icc.mpr hrs.le) ordConnected_Icc
    refine ⟨hz.nonempty,hz.interval,hz.cont,fun _ ht => ⟨ht,trivial⟩,fun _ t ht => ?_⟩
    rw [← he (show (t,trajectory univ V u a t) ∈ Slab.side (Icc r s) E from ⟨ht,trivial⟩)]
    exact hz.hasDerivWithinAt t ht
  refine ⟨flow univ V,
    ⟨flowDomain univ V,isOpen_flowDomain isOpen_univ hr le_top,fun p hp =>
      hm _ hp.2.1 _ hp.1,smooth_flow isOpen_univ hv.contDiffOn⟩,
    hsol,fun u _ => h₀ u,?_,?_⟩
  · intro u hu a w hw ha
    have hvw : Solution univ V (Icc r s) w := by
      refine ⟨hw.nonempty,hw.interval,hw.cont,fun _ _ => trivial,fun _ t ht => ?_⟩
      rw [he (hw.graph t ht)]
      exact hw.hasDerivWithinAt t ht
    exact fun _ ht => hvw.flow_eq isOpen_univ hr le_top hu ha ht
  intro u hu a t ht
  have h := BoundedFlow.displacement (hsol u hu a) hb hu ht
  change ‖flow univ V (t,u,a) - flow univ V (u,u,a)‖ ≤ _ at h
  rwa [h₀] at h

end Curvature.Optical
