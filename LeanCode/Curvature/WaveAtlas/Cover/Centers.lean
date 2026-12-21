import Curvature.WaveAtlas.Cover.End

/-!
# Finite bands of translated chart centers

For `st:fd203-3:cover` cover an entire compact annulus by inner
balls centered in that annulus. Adjoin the translations to the
core list, skipping centers whose full chart already occurs in
the original list. A second use on the enlarged layout will supply
the finite selection required by the wave collar.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Green (endCap endTail)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H : ℝ} {N : ℕ}

namespace Layout

variable (L : Layout Y r R N)

omit [ChartedSpace X Y] in
theorem inner_eq_of_agree {c d : OpenPartialHomeomorph Y X} (he : c.EqOnSource d) (r : ℝ) :
    c.source ∩ c ⁻¹' ball (0:X) r = d.source ∩ d ⁻¹' ball (0:X) r := by
  ext x
  rw [mem_inter_iff,mem_inter_iff,← he.source_eq]
  exact and_congr_right fun hx => by rw [mem_preimage,mem_preimage,he.eqOn hx]

theorem inner_center (p : Center r R) {x : Y} (hx : x ∈ L.Φ.source)
    (hy : L.Φ x ∈ ball p.val r) : x ∈ L.inner (.inr p) := by
  refine ⟨⟨hx,ball_subset_ball (by linarith [L.r_mem.1] : r ≤ 2*r) hy⟩,?_⟩
  change L.Φ x - p.val ∈ ball (0:X) r
  rwa [mem_ball_zero_iff,← dist_eq_norm,← mem_ball]

include L in
theorem center_cover (B : ℝ) :
    ∃ S : Finset (Center r R),
      (∀ p ∈ S, R+5*r/2 ≤ ‖p.val‖ ∧ ‖p.val‖ ≤ B) ∧
      ∀ y ∈ annulus (R+5*r/2) B, ∃ p ∈ S, y ∈ ball p.val r := by
  classical
  let V := annulus (R+5*r/2) B
  let f (z : V) : Center r R := ⟨z.val,by linarith [z.property.1,L.r_mem.1]⟩
  obtain ⟨s,hs⟩ := (annulus_compact (R+5*r/2) B).elim_finite_subcover
    (fun z : V => ball z.val r) (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self L.r_mem.1⟩)
  refine ⟨s.image f,?_,?_⟩
  · intro p hp
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
    exact z.property
  · intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (hs hy)
    exact ⟨f z,Finset.mem_image_of_mem _ hz,hzy⟩

def Fresh (p : Center r R) := ¬ ∃ i, (L.translated p).EqOnSource (L.φ i)

/-- The finite list keeps all old chart indices. -/
theorem finite_band (B : ℝ) :
    ∃ T : Finset (Index r R N),
      (∀ i, Sum.inl i ∈ T) ∧
      (∀ p, Sum.inr p ∈ T → L.Fresh p ∧ R+5*r/2 ≤ ‖p.val‖ ∧ ‖p.val‖ ≤ B) ∧
      endCap L.Φ B ⊆ ⋃ j ∈ T, L.inner j := by
  classical
  obtain ⟨S,hS,hs⟩ := L.center_cover B
  let T : Finset (Index r R N) :=
    Finset.univ.image Sum.inl ∪ (S.filter L.Fresh).image Sum.inr
  have ht (i : Fin N) : Sum.inl i ∈ T :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨T,ht,?_,?_⟩
  · intro p hp
    have hh : p ∈ S ∧ L.Fresh p := by simpa [T] using hp
    exact ⟨hh.2,hS p hh.1⟩
  · intro x hx
    by_cases h : x ∈ endCap L.Φ (R+3*r)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (L.cap_cover h)
      exact mem_iUnion₂.mpr ⟨.inl i,ht i,hi⟩
    have he : x ∈ endTail L.Φ (R+3*r) := not_not.mp h
    obtain ⟨p,hp,hy⟩ := hs (L.Φ x)
      ⟨by linarith [L.r_mem.1,show R+3*r < ‖L.Φ x‖ from he.2],(Green.cap_mem he.1).mp hx⟩
    have hz := L.inner_center p he.1 hy
    by_cases hf : L.Fresh p
    · exact mem_iUnion₂.mpr ⟨.inr p,Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hf⟩)),hz⟩
    obtain ⟨i,hi⟩ := not_not.mp hf
    exact mem_iUnion₂.mpr ⟨.inl i,ht i,(inner_eq_of_agree hi r).le hz⟩

end Layout
end Curvature.WaveAtlas
