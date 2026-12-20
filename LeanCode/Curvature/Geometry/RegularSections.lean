import Curvature.Geometry.AtlasConnection

/-!
# Smooth fields on open sets and the bracket

A section over an open set is represented by a total dependent function, with
regularity required only on the open set. All formulas are invariant under
changes of the representative off the set.
-/

open Filter Module Set IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ ξ : OpenPartialHomeomorph M E} {p : M} {U : Set M}
    {X Y : ∀ p : M, TangentSpace 𝓘(ℝ, E) p}

local notation "I" => 𝓘(ℝ, E)

/-- Component regularity in a single compatible chart is equivalent to regularity
of the section at that point. -/
theorem vectorCoords_regularAt_iff (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    {k : ℕ∞ω} (hk : k + 1 ≤ ∞) :
    ContDiffAt ℝ k (vectorCoords χ X) (χ p) ↔ ContMDiffAt I (I).tangent k (T% X) p := by
  letI := FiniteDimensional.complete ℝ E
  let X' := mpullback I I χ.symm X
  have hi := contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)
  have hc := contMDiffAt_of_mem_maximalAtlas hχ hp
  have hD : (mfderiv I I χ p).IsInvertible := ⟨differential hχ hp, rfl⟩
  have hD' : (mfderiv I I χ.symm (χ p)).IsInvertible := ⟨(differential hχ hp).symm, rfl⟩
  constructor
  · intro h
    have H : ContMDiffAt I (I).tangent k (T% X') (χ p) :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr h
    apply (H.mpullback_vectorField_preimage hc hD hk).congr_of_eventuallyEq
    filter_upwards [χ.open_source.mem_nhds hp] with z hz
    have he : mpullback I I χ X' z = X z := by
      rw [mpullback_apply]
      change ((mfderiv I I χ z : TangentSpace I z →L[ℝ] E).inverse) (vectorCoords (E := E) χ X (χ z)) = X z
      rw [vectorCoords_apply hχ hz]
      exact (show (mfderiv I I χ z).IsInvertible from ⟨differential hχ hz, rfl⟩).inverse_apply_self _
    exact congrArg (fun v : TangentSpace I z => (⟨z, v⟩ : TangentBundle I M)) he.symm
  · intro h
    have H : ContMDiffAt I (I).tangent k (T% X) (χ.symm (χ p)) := by rwa [χ.left_inv hp]
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
      (H.mpullback_vectorField_preimage hi hD' hk)

/-- Coordinates are regular on the image of the portion in the given open set. -/
theorem vectorCoords_regularOn (hχ : χ ∈ maximalAtlas I ∞ M)
    {k : ℕ∞ω} (hk : k + 1 ≤ ∞) (ho : IsOpen U) (hX : ContMDiffOn I (I).tangent k (T% X) U) :
    ContDiffOn ℝ k (vectorCoords χ X) (χ.target ∩ χ.symm ⁻¹' U) := by
  apply (χ.isOpen_inter_preimage_symm ho).contDiffOn_iff.mpr
  intro z hz
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hz.1
  have hu : p ∈ U := by
    have H : χ.symm (χ p) ∈ U := hz.2
    rwa [χ.left_inv hp] at H
  exact (vectorCoords_regularAt_iff hχ hp hk).mpr (hX.contMDiffAt (ho.mem_nhds hu))

theorem regularOn_iff_coords {k : ℕ∞ω} (hk : k + 1 ≤ ∞) (ho : IsOpen U) :
    ContMDiffOn I (I).tangent k (T% X) U ↔
      ∀ χ ∈ maximalAtlas I ∞ M, ContDiffOn ℝ k (vectorCoords χ X) (χ.target ∩ χ.symm ⁻¹' U) := by
  refine ⟨fun h χ hχ => vectorCoords_regularOn hχ hk ho h, ?_⟩
  intro h p hp
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hm := mem_chart_source E p
  have H := χ.isOpen_inter_preimage_symm ho
  have hy : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
    ⟨χ.map_source hm, show χ.symm (χ p) ∈ U by rwa [χ.left_inv hm]⟩
  exact ((vectorCoords_regularAt_iff hχ hm hk).mp
    ((h χ hχ).contDiffAt (H.mem_nhds hy))).contMDiffWithinAt

/-- The transition rule in `st:geometry:bracket` in all model directions. -/
theorem bracket_transition (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hp' : p ∈ ξ.source)
    (hX : MDifferentiableAt I (I).tangent (T% X) p)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p) :
    fderiv ℝ (ξ ∘ χ.symm) (χ p)
      (lieBracket ℝ (vectorCoords χ X) (vectorCoords χ Y) (χ p)) =
      lieBracket ℝ (vectorCoords ξ X) (vectorCoords ξ Y) (ξ p) := by
  rw [lieBracket_eq, lieBracket_eq]
  dsimp only
  rw [← chart_bracket hχ hp hX hY, ← chart_bracket hξ hp' hX hY,
    transition_apply hχ hp hξ hp', ContinuousLinearEquiv.symm_apply_apply]

theorem bracket_continuous (ho : IsOpen U) (hX : ContMDiffOn I (I).tangent 1 (T% X) U)
    (hY : ContMDiffOn I (I).tangent 1 (T% Y) U) :
    ContinuousOn (T% (mlieBracket I X Y)) U := by
  letI := FiniteDimensional.complete ℝ E
  letI : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2 : minSmoothness ℝ 2 ≤ ∞)
  letI : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le
    (show (((1 : ℕ∞) : ℕ∞ω) + 1) ≤ ∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  apply (contMDiffOn_zero_iff («I» := I) (I' := (I).tangent)).mp
  intro p hp
  exact ((hX.contMDiffAt (ho.mem_nhds hp)).mlieBracket_vectorField
    (m := 0) (n := 1) (hY.contMDiffAt (ho.mem_nhds hp)) (by simp)).contMDiffWithinAt

theorem bracket_smooth (ho : IsOpen U) (hX : ContMDiffOn I (I).tangent ∞ (T% X) U)
    (hY : ContMDiffOn I (I).tangent ∞ (T% Y) U) :
    ContMDiffOn I (I).tangent ∞ (T% (mlieBracket I X Y)) U := by
  letI := FiniteDimensional.complete ℝ E
  letI : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2 : minSmoothness ℝ 2 ≤ ∞)
  letI : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro p hp
  exact ((hX.contMDiffAt (ho.mem_nhds hp)).mlieBracket_vectorField
    (m := ⊤) (n := ⊤) (hY.contMDiffAt (ho.mem_nhds hp)) (by simp)).contMDiffWithinAt

end Curvature.Atlas
