import Curvature.Initial.StripSelection.Domain

/-!
# Spatial derivatives on and beyond the closed strip

Each physical inverse has a smooth open extension obtained
by continuing its maximal solution past time two. Whole-domain
comparison therefore identifies all spatial jets even on a face.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.StripSelection
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase S2)
open Continuity (times box Incoming)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis)
open Local (rotate)
open Strip (Uniform Directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {e D CL CG : ℝ} {g k : Field}
open Continuity (region)
open Continuity.Transport (transpose_left transpose_right)
open Strip.Charts (whole physical physicalDomain)
open Parabolic.Graph (vertical horizontal)
open Parabolic.Continuation (domain)

variable {Q : Matrix3} {T : WithTop ℝ} {w : Sphere} {x : Ambient}

open Strip.Charts (below)
open GraphExtension (plus)

theorem below_whole {f : Label → ℝ} {t : ℝ} (h : Strip.Charts.OpenChart T g k f t)
    (ht : (t:WithTop ℝ) < T) : below t f ⊆ whole T f := by
  rw [← h.range_eq]
  rintro _ ⟨⟨s,y⟩,hs,rfl⟩
  rcases lt_or_ge s (-2) with h₀|h₀
  · right
    change vertical (Φ (plus f) (s,y)) < -2
    rw [Parabolic.Graph.vertical_Φ,GraphExtension.below h₀]
    exact h₀
  · left
    exact ⟨(s,y),⟨⟨h₀,(WithTop.coe_lt_coe.mpr (show s < t from hs.1)).trans ht⟩,trivial⟩,
      (GraphExtension.Phi_at h₀ y).symm⟩

private theorem physical_regular {V : Set Ambient} {φ : Ambient → ℝ}
    (ho : IsOpen V) (hs : ContDiffOn ℝ ∞ φ V)
    (hr : ∀ y ∈ V, fderiv ℝ φ y ≠ 0) (hQ : Qᵀ * Q = 1)
    (hx : euclideanOperator Qᵀ x ∈ V) :
    fderiv ℝ (φ ∘ euclideanOperator Qᵀ) x ≠ 0 := by
  rw [fderiv_comp x ((hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    (euclideanOperator Qᵀ).differentiableAt,ContinuousLinearMap.fderiv]
  intro he
  apply hr _ hx
  ext y
  have hh := DFunLike.congr_fun he (euclideanOperator Q y)
  rwa [ContinuousLinearMap.comp_apply,transpose_left hQ,_root_.zero_apply] at hh

private theorem envelope_of_axes {t : ℝ} {f : Label → ℝ}
    (hQ : Qᵀ * Q = 1) (h : Strip.Charts.OpenChart T g k f t) (ht : (t:WithTop ℝ) < T)
    (hx : euclideanOperator Qᵀ x ∈ region 2 f) :
    ∃ V : Set Ambient, IsOpen V ∧ x ∈ V ∧
      V ⊆ physicalDomain Q T f ∧ ContDiffOn ℝ ∞ (physical Q T f) V ∧
      fderiv ℝ (physical Q T f) x ≠ 0 := by
  let L := euclideanOperator Qᵀ
  have hh : ContDiffOn ℝ ∞ (physical Q T f) (L ⁻¹' below t f) :=
    h.smooth.comp L.contDiff.contDiffOn (fun _ hz => hz)
  exact ⟨L ⁻¹' below t f,h.open_set.preimage L.continuous,h.contains hx,
    preimage_mono (below_whole h ht),hh,
    physical_regular h.open_set h.smooth h.regular hQ (h.contains hx)⟩

variable (U : Uniform e D CL CG g k) (B : Frame)

def spatial (w : Sphere) (x : Ambient) := (phase U B).u (x,w)

theorem envelope (hx : x ∈ (phase U B).S w) :
    ∃ V : Set Ambient, IsOpen V ∧ x ∈ V ∧
      V ⊆ physicalDomain (B.Q w) (U.S (B.Q w)) ((phase U B).f w) ∧
      ContDiffOn ℝ ∞ (spatial U B w) V ∧ fderiv ℝ (spatial U B w) x ≠ 0 := by
  obtain ⟨t,ht,ht'⟩ := Local.Maximal.later (U.member (B.Q w) (B.orthogonal w)).later
  have h := (U.member (B.Q w) (B.orthogonal w)).chart U.local_data (B.orthogonal w) ht ht'
  exact envelope_of_axes (B.orthogonal w) h ht' ((frame_region U B w x).mp hx)

theorem regular (w : Sphere) (x : Ambient) (hx : x ∈ (phase U B).S w) :
    (phase U B).du w x ≠ 0 := by
  obtain ⟨_,ho,hx',_,hs,hr⟩ := envelope U B hx
  change fderivWithin ℝ (spatial U B w) ((phase U B).S w) x ≠ 0
  rw [((hs.contDiffAt (ho.mem_nhds hx')).differentiableAt (by simp)).fderivWithin
    ((phase U B).unique w x hx)]
  exact hr

theorem continuous_jet (w : Sphere) (n : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ n (spatial U B w)) ((phase U B).S w) := by
  intro x hx
  obtain ⟨_,ho,hx',_,hs,_⟩ := envelope U B hx
  have h := (hs.continuousOn_iteratedFDerivWithin
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) ho.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen n ho).symm
  exact (h.continuousAt (ho.mem_nhds hx')).continuousWithinAt

theorem jets (hQ : Qᵀ * Q = 1) (hw : euclideanOperator Q (axis 2) = w.val)
    (v : Incoming (rotate Q g) (rotate Q k) T)
    (hx : x ∈ (phase U B).S w) :
    spatial U B w x = physical Q T v.solution.f x ∧
    ∀ n : ℕ, iteratedFDeriv ℝ n (spatial U B w) x =
      iteratedFDeriv ℝ n (physical Q T v.solution.f) x := by
  obtain ⟨_,ho,hv,hd,_,_⟩ := envelope U B hx
  have he := (Strip.Charts.overlap U.local_data hQ (B.orthogonal w)
    ((B.last w).trans hw.symm) v (U.member _ (B.orthogonal w)).graph).2.2
  have hh : spatial U B w =ᶠ[𝓝 x] physical Q T v.solution.f :=
    he.eventuallyEq_of_mem (mem_of_superset (ho.mem_nhds hv) hd)
  exact ⟨hh.eq_of_nhds,fun n => (hh.iteratedFDeriv ℝ n).eq_of_nhds⟩

end Curvature.Initial.StripSelection
