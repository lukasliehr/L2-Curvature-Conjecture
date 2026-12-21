import Curvature.Measure.Coarea.SpacetimeChart.Atlas

/-!
# The level hypersurfaces and their embedded sections

For st:coarea:spacetime-chart, use the actual u-level with the atlas
from the relative charts. The boundary consists of exactly its points
on the boundary of the given spacetime.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)


local notation "R" => (𝓡∂ 3)

variable [IsManifold I ∞ M]

def spacetimeSplit : E ≃L[ℝ] (ℝ × ℝ) × Plane :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod, h.dimension,Plane])

theorem patch_exists {s : ℝ} (p : Sheet u s) : Nonempty (SheetPatch I J t h.spacetimeSplit p) := by
  obtain ⟨X,hx⟩ := h.adapted h.spacetimeSplit p.val
  obtain ⟨e⟩ := inward_exists (h.values p.val)
  exact ⟨⟨X,hx,e⟩⟩

def atlas (s : ℝ) : SheetAtlas I J t u h.spacetimeSplit s where
  clock := h.clock.continuous
  patch p := Classical.choice (h.patch_exists p)

theorem sheet_boundary (s : ℝ) (p : Sheet u s) :
    letI := (h.atlas s).charted
    (R).IsBoundaryPoint p ↔ I.IsBoundaryPoint p.val := by
  letI := (h.atlas s).charted
  rw [(h.atlas s).boundary p, ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h.interior]

theorem sheet_tangent (s : ℝ) (p : Sheet u s) :
    letI := (h.atlas s).charted
    LinearMap.range (mfderiv R I (Subtype.val : Sheet u s → M) p).toLinearMap =
      LinearMap.ker (mvfderiv I u p.val).toLinearMap := by
  letI := (h.atlas s).charted
  letI := (h.atlas s).manifold
  letI := tangent_finite I p.val
  have hd := (h.atlas s).inclusion.mdifferentiable (by simp) p
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    have H := mfderiv_comp_apply p (h.smooth_u.mdifferentiable p.val) hd v
    rw [show (u ∘ (Subtype.val : Sheet u s → M)) = (fun _ => s) from funext fun x => x.property,
      mfderiv_const] at H
    exact H.symm
  · let L := (mvfderiv I u p.val).toLinearMap
    have hs : Function.Surjective L := by
      intro c
      obtain ⟨v,hv⟩ := h.labels_surjective p.val (0,c)
      exact ⟨v,congrArg Prod.snd hv⟩
    have H := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,tangent_finrank,h.dimension] at H
    rw [LinearMap.finrank_range_of_inj ((h.atlas s).immersion p),tangent_finrank]
    change finrank ℝ (LinearMap.ker L) ≤ finrank ℝ SheetModel
    rw [show finrank ℝ SheetModel = 3 from finrank_euclideanSpace_fin]
    omega

def sectionToSheet (r : J) (s : ℝ) (x : h.sectionDomain r s) : Sheet u s :=
  ⟨h.sectionInclusion r s x,x.property.2⟩

omit [IsManifold I ∞ M] in
theorem sectionToSheet_embedding (r : J) (s : ℝ) : Topology.IsEmbedding (h.sectionToSheet r s) :=
  Topology.IsEmbedding.of_comp
    (((h.section_embedding r s).continuous).subtype_mk (fun x => x.property.2))
    continuous_subtype_val (h.section_embedding r s)

omit [IsManifold I ∞ M] in
theorem sectionToSheet_range (r : J) (s : ℝ) :
    range (h.sectionToSheet r s) = {p : Sheet u s | t p.val = r.val} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact h.toTemporalSlab.level r x.val
  · intro hp
    have H : p.val ∈ h.sectionSet r.val s := ⟨hp,p.property⟩
    rw [← h.section_range] at H
    obtain ⟨x,hx⟩ := H
    exact ⟨x,Subtype.ext hx⟩

variable [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]

theorem sectionToSheet_smooth (r : J) (s : ℝ) :
    letI := (h.embedded r s).charted
    letI := (h.atlas s).charted
    ContMDiff 𝓘(ℝ,Plane) R ∞ (h.sectionToSheet r s) := by
  letI := (h.embedded r s).charted
  letI := (h.atlas s).charted
  exact contMDiffOn_univ.mp ((h.atlas s).corestrict (f := h.sectionToSheet r s)
    (h.section_smooth r s).contMDiffOn)

theorem sectionToSheet_injective (r : J) (s : ℝ) (x : h.sectionDomain r s) :
    letI := (h.embedded r s).charted
    letI := (h.atlas s).charted
    Function.Injective (mfderiv 𝓘(ℝ,Plane) R (h.sectionToSheet r s) x) := by
  letI := (h.embedded r s).charted
  letI := (h.atlas s).charted
  intro v w he
  apply h.section_injective r s x
  have H := mfderiv_comp x ((h.atlas s).inclusion.mdifferentiable (by simp) _)
    ((h.sectionToSheet_smooth r s).mdifferentiable (by simp) x)
  change mfderiv 𝓘(ℝ,Plane) I (Subtype.val ∘ h.sectionToSheet r s) x v =
    mfderiv 𝓘(ℝ,Plane) I (Subtype.val ∘ h.sectionToSheet r s) x w
  rw [H]
  exact congrArg (mfderiv R I Subtype.val _) he

end Curvature.Coarea.NullSetting
