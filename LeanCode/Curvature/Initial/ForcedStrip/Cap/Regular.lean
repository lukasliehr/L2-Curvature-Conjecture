import Curvature.Initial.ForcedStrip.Cap.Geometry
import Curvature.Initial.ForcedStrip.Cap.Variation

/-!
# Calculus of the smooth restrictions

The three arguments of (P1) have local smooth extensions on every
strip. In particular a spatial derivative of a variation is still
a restriction, even when the point is on an angularly moving face.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form)

namespace Regular

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set Ambient} {u : Ambient → E}

theorem smooth (h : Regular S u) : ContDiffOn ℝ ∞ u S := by
  intro x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h x hx
  refine (hv.contDiffAt (ho.mem_nhds hxO)).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxO)]
    with y hy hy' using (he ⟨hy',hy⟩).symm

theorem post (h : Regular S u) {φ : E → G} (hφ : ContDiff ℝ ∞ φ) :
    Regular S (fun x => φ (u x)) := by
  intro x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h x hx
  exact ⟨O,φ ∘ v,ho,hxO,hφ.comp_contDiffOn hv,fun _ hy => congrArg φ (he hy)⟩

theorem differential (h : Regular S u) (hs : UniqueDiffOn ℝ S) :
    Regular S (fderivWithin ℝ u S) := by
  intro x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h x hx
  refine ⟨O,fderiv ℝ v,ho,hxO,hv.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞),?_⟩
  intro y hy
  have hh : v =ᶠ[𝓝[S] y] u := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy.1)]
      with z hz hz' using he ⟨hz',hz⟩
  have hd := (hv.contDiffAt (ho.mem_nhds hy.1)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hs y hy.2)).symm.trans
    (hh.fderivWithin_eq_of_mem hy.2)

theorem apply {L : Ambient → E →L[ℝ] G} (h : Regular S L) (k : Regular S u) :
    Regular S (fun x => L x (u x)) := by
  intro x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h x hx
  obtain ⟨P,a,hp,hxP,ha,hh⟩ := k x hx
  refine ⟨O ∩ P,fun y => v y (a y),ho.inter hp,⟨hxO,hxP⟩,
    (hv.mono inter_subset_left).clm_apply (ha.mono inter_subset_right),?_⟩
  intro y hy
  dsimp only
  rw [he ⟨hy.1.1,hy.2⟩,hh ⟨hy.1.2,hy.2⟩]

end Regular

variable {CL ε : ℝ} {F : Phase} {g k : Field} (H : S1 CL ε g k) (h : S2 F)
    {w : Sphere}
include H h

theorem S2.regular_nScalar {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ) :
    Regular (F.S w) (F.nScalar g w φ) := by
  have he : F.nScalar g w φ = fun x => fderivWithin ℝ φ (F.S w) x (F.N g w x) :=
    funext fun x => F.nScalar_eq H.data.positive w x φ
  rw [he]
  exact (hφ.differential (F.unique w)).apply ((h.joint_N H).restrict w)

end Curvature.Initial.ForcedStrip
