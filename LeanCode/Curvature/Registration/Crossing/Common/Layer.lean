import Curvature.Registration.Graph
import Curvature.Registration.Gauge.Buffer.Domain

/-!
# Uniform agreement above an expanding cap

For `sc:registration:crossing-cap`, an open set containing the closed
cap contains a cylinder with a *larger* spatial radius. Continuity of
the prescribed radius then gives coverage of every expanding section
near the cut. In each such ball agreement at the centre propagates to
every label by connectedness.
-/

open Filter Metric Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Model)

variable {b T : ℝ} {R : ℝ → ℝ} {A : Set Model}

theorem cap_subset_coordinates
    (hk : ∀ x ∈ closedBall (0:X) (R b), (b,x) ∈ A) :
    Gauge.cap b (R b) ⊆ Einstein.spacetime.symm ⁻¹' A := by
  intro z hz
  change (z 0, Einstein.spacePart z) ∈ A
  rw [hz.1]
  exact hk _ (mem_closedBall_zero_iff.mpr hz.2)

theorem expanding_box (hR : ContinuousAt R b) (hr : 0 < R b) (ha : IsOpen A)
    (hk : ∀ x ∈ closedBall (0:X) (R b), (b,x) ∈ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Model, |z.1-b| ≤ δ →
      ‖z.2‖ ≤ max (R b) (R z.1) → z ∈ A := by
  obtain ⟨d,r,hd,hr',hs⟩ := Gauge.cylinder_buffer hr
    (ha.preimage Einstein.spacetime.symm.continuous) (cap_subset_coordinates hk)
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.mem_iff.mp
    (hR.preimage_mem_nhds (isOpen_Iio.mem_nhds hr'))
  refine ⟨min d ε,lt_min hd hε,?_⟩
  rintro ⟨s,x⟩ hδ hx
  obtain ⟨ht,hδ'⟩ := le_min_iff.mp (show |s-b| ≤ min d ε from hδ)
  have ht' : s ∈ Icc (b-d) (b+d) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    constructor <;> linarith
  have hr'' : R s < r := he (show s ∈ closedBall b ε by rwa [mem_closedBall,Real.dist_eq])
  have hx' : x ∈ closedBall 0 r :=
    mem_closedBall_zero_iff.mpr (hx.trans (max_le hr'.le hr''.le))
  have h := hs s ht' x hx'
  change Einstein.spacetime.symm (Einstein.spacetime (s,x)) ∈ A at h
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h

variable {M : Type*} [TopologicalSpace M] [T2Space M]
    {e : OpenPartialHomeomorph M Model} {ψ : Model → M} {p : M}

theorem upper_agreement (hT : b < T) (hR : ContinuousAt R b) (hr : 0 < R b)
    (hk : ∀ x ∈ closedBall (0:X) (R b), (b,x) ∈ e.target)
    (hp : p ∈ e.source) (hl : Tendsto (fun s => ψ (s,0)) (𝓝[>] b) (𝓝 p))
    (hc : ContinuousOn ψ (graphDomain b T R))
    (hf : ∀ z ∈ graphDomain b T R, e (ψ z) = z) :
    ∃ ε : ℝ, 0 < ε ∧ b+ε < T ∧ ∀ z : Model, z.1 ∈ Ioo b (b+ε) →
      ‖z.2‖ < R z.1 → z ∈ e.target ∧ e.symm z = ψ z := by
  obtain ⟨δ,hδ,hbox⟩ := expanding_box hR hr e.open_target hk
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hl.eventually (e.open_source.eventually_mem hp))
  change b < u at hu
  let ε := min δ (min (u-b) ((T-b)/2))
  have hε : 0 < ε := lt_min hδ (lt_min (by linarith) (by linarith))
  have h₁ : ε ≤ δ := min_le_left _ _
  have h₂ : ε ≤ u-b := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : ε ≤ (T-b)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have h₄ : b + ε < T := by linarith
  refine ⟨ε,hε,h₄,?_⟩
  rintro ⟨s,x⟩ ⟨hbs,hse⟩ hx
  change b < s at hbs
  change s < b + ε at hse
  change ‖x‖ < R s at hx
  let L : X → Model := fun y => (s,y)
  let B := ball (0:X) (R s)
  have hL : Continuous L := continuous_const.prodMk continuous_id
  have hm : MapsTo L B (graphDomain b T R) := fun y hy =>
    ⟨⟨hbs,(hse.trans h₄).le⟩,mem_ball_zero_iff.mp hy⟩
  have hn : MapsTo L B e.target := fun y hy => hbox (s,y)
    (by rw [abs_of_pos (sub_pos.mpr hbs)]; linarith)
    ((mem_ball_zero_iff.mp hy).le.trans (le_max_right _ _))
  have h₀ : (0:X) ∈ B := mem_ball_self ((norm_nonneg x).trans_lt hx)
  have hψ : ψ (s,0) ∈ e.source := hu' (show s ∈ Ioc b u from ⟨hbs,by linarith⟩)
  have he : EqOn (e.symm ∘ L) (ψ ∘ L) B := by
    refine inverse_agreement_on (F := e) (convex_ball (0:X) _).isPreconnected
      (e.continuousOn_symm.comp hL.continuousOn hn) (hc.comp hL.continuousOn hm)
      (fun _ hy => (e.right_inv (hn hy)).trans (hf _ (hm hy)).symm)
      (fun _ hy => ⟨e.source,e.open_source.mem_nhds (e.map_target (hn hy)),e.injOn⟩)
      ⟨0,h₀,?_⟩
    exact (congrArg e.symm (hf _ (hm h₀))).symm.trans (e.left_inv hψ)
  exact ⟨hn (mem_ball_zero_iff.mpr hx),he (mem_ball_zero_iff.mpr hx)⟩

end Curvature.Registration
