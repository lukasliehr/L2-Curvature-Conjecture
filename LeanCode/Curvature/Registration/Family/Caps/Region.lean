import Curvature.Registration.Family.Geometry.Region

/-!
# The two retained caps

Lemma 125.14 (`st:fd188-2:caps`). The earlier cap uses the closed
comparison inequality. Its parameter set, graph and physical image
are compact, whether or not its boundary has graph measure zero.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.FamilyGeometry

open Harmonic (X)
open Temporal (Model)

variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

def Γ := {z ∈ G.Ω | z.1 = G.h z.2}
def graphBase := G.graph ⁻¹' G.Ω
def terminalFace (_G : FamilyGeometry W F R ψ) := (fun x : X => ((0:ℝ),x)) '' ball 0 F.Rin

theorem graph_base_bound : G.graphBase ⊆ closedBall (0:X) F.R₁ := by
  intro x hx
  have hh : G.graph x ∈ G.Ω := hx
  exact mem_closedBall_zero_iff.mpr (hh.2.2.trans (G.radius_bounds ⟨hh.1,hh.2.1.2⟩).2)

theorem graph_base_sub : G.graphBase ⊆ ball (0:X) F.RU :=
  G.graph_base_bound.trans (closedBall_subset_ball F.middle)

theorem graph_base_image : G.graph '' G.graphBase = G.Γ := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,rfl⟩
  · rintro ⟨hz,he⟩
    have hh : G.graph z.2 = z := Prod.ext he.symm rfl
    exact ⟨z.2,show G.graph z.2 ∈ G.Ω from hh.symm ▸ hz,hh⟩

theorem Γ_sub : G.Γ ⊆ G.ΓU := by
  rw [← G.graph_base_image]
  exact image_mono G.graph_base_sub

theorem compact_Γ : IsCompact G.Γ :=
  G.compact.of_isClosed_subset
    (G.compact.isClosed.isClosed_eq continuous_fst.continuousOn
      (G.height_smooth.continuousOn.comp continuous_snd.continuousOn
        fun _ hz => mem_ball_zero_iff.mpr (G.region_subset hz).1)) fun _ h => h.1

theorem graph_base_compact : IsCompact G.graphBase := by
  have he : Prod.snd '' G.Γ = G.graphBase := by
    rw [← G.graph_base_image,image_image]
    exact image_id _
  exact he ▸ G.compact_Γ.image continuous_snd

theorem graph_base_U : G.pa '' G.graphBase ⊆ G.U :=
  (image_mono G.graph_base_sub).trans G.graphs.2.2.1

theorem terminal_sub : G.terminalFace ⊆ G.Ω := by
  rintro z ⟨x,hx,rfl⟩
  have ht := mem_ball_zero_iff.mp hx
  exact G.mem_region.mpr ⟨G.cap_mem (ht.trans (F.inner.trans F.R₁_lt)),
    (show ‖x‖ ≤ (F.R₁ + F.Rin)/2 by linarith [F.inner]).trans G.terminal_radius⟩

theorem cap_images :
    (fun z => (G.Φ z).val) '' G.Γ = Subtype.val '' (G.pa '' G.graphBase) ∧
    (fun z => (G.Φ z).val) '' G.terminalFace = Subtype.val '' G.inner := by
  rw [← G.graph_base_image,terminalFace,inner,image_image,image_image,image_image,image_image]
  refine ⟨EqOn.image_eq ?_,EqOn.image_eq ?_⟩
  · intro x hx
    exact (G.past _ ((mem_ball_zero_iff.mp (G.graph_base_sub hx)).trans
      (F.outer.trans F.margin))).symm
  · intro x hx
    exact (G.terminal x ((mem_ball_zero_iff.mp hx).trans (F.inner.trans F.R₁_lt))).symm

end Curvature.Registration.FamilyGeometry
