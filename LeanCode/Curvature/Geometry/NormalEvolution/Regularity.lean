import Curvature.Geometry.NormalEvolution.Basic
import Curvature.Geometry.ParameterRegularity.Along

/-!
# First regularity on open parameter domains

For `st:fd010-1:normal-second-form`, pass to a smaller product box
in a chart. The spatial line through a point stays on its time slice,
so the lapse only needs the smoothness assumed on each such slice.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalEvolution

open AlongMap

variable {d : ℕ} {O : Set (Param d)} {x : Param d}
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem box {f : Param d → E} (h : Parameter.OnBoxes O f) (ho : IsOpen O) (hx : x ∈ O) :
    ∃ J U, x ∈ interior J ×ˢ U ∧ Parameter.Regular J U f := by
  obtain ⟨V,U,hV,hxV,hU,hxU,hsub⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hx)
  obtain ⟨a,b,hxI,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hxV)
  have ht : x.1 ∈ interior (Ioo a b) := by rw [isOpen_Ioo.interior_eq]; exact hxI
  exact ⟨Ioo a b,U,⟨ht,hxU⟩,h _ _ ordConnected_Ioo ⟨_,ht⟩ hU
    ((prod_mono hab Subset.rfl).trans hsub)⟩

private theorem line_smul {f : Param d → ℝ} {w : Param d → E} {t : Param d}
    (hf : HasLineDerivAt ℝ f (part t f x) x t) (hw : HasLineDerivAt ℝ w (part t w x) x t) :
    part t (fun y => f y • w y) x = part t f x • w x + f x • part t w x := by
  rw [add_comm]
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt at *
  simpa only [zero_smul,add_zero] using! hf.smul hw

variable [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}
    {X : Param d → M} {T : Field E X} {n : Param d → ℝ}

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,Param d)

namespace Data

variable (h : Data g O X T n)
include h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chart_domain {χ : OpenPartialHomeomorph M E} : IsOpen (O ∩ X ⁻¹' χ.source) :=
  h.continuous.isOpen_inter_preimage h.isOpen χ.open_source

omit [FiniteDimensional ℝ E] in
theorem joint : ContMDiffOn J I 1 X O := by
  intro x hx
  let χ := chartAt E (X x)
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) (X x)
  have hp := mem_chart_source E (X x)
  obtain ⟨A,U,hxu,hh⟩ := box (h.map χ hχ) h.chart_domain (x := x) ⟨hx,hp⟩
  apply ContMDiffAt.contMDiffWithinAt
  refine (contMDiffAt_iff_target_of_mem_source hp).mpr
    ⟨h.continuous.continuousAt (h.isOpen.mem_nhds hx),?_⟩
  exact contMDiffAt_iff_contDiffAt.mpr
    (hh.joint.contDiffAt ((isOpen_interior.prod hh.openSpace).mem_nhds hxu))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem regular (a : Param d) : Regular O a T := by
  intro χ hχ x hx hp
  obtain ⟨A,U,hxu,hh⟩ := box (h.normal χ hχ) h.chart_domain (x := x) ⟨hx,hp⟩
  exact of_contDiffAt _ (hh.joint.contDiffAt ((isOpen_interior.prod hh.openSpace).mem_nhds hxu))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem mixed_time (i : Fin d) : MixedMap E O (time d) (space i) X := by
  letI := FiniteDimensional.complete ℝ E
  intro χ hχ x hx hp
  obtain ⟨A,U,hxu,hh⟩ := box (h.map χ hχ) h.chart_domain (x := x) ⟨hx,hp⟩
  exact hh.mixed_time i hxu

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem mixed_space (i j : Fin d) : MixedMap E O (space i) (space j) X := by
  intro χ hχ x hx hp
  obtain ⟨A,U,hxu,hh⟩ := box (h.map χ hχ) h.chart_domain (x := x) ⟨hx,hp⟩
  exact hh.mixed_space i j hxu

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem mixed_normal (i : Fin d) : Mixed O (time d) (space i) T := by
  letI := FiniteDimensional.complete ℝ E
  intro χ hχ x hx hp
  obtain ⟨A,U,hxu,hh⟩ := box (h.normal χ hχ) h.chart_domain (x := x) ⟨hx,hp⟩
  exact hh.mixed_time i hxu

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem lapse_diff (hx : x ∈ O) (i : Fin d) :
    HasLineDerivAt ℝ n (part (space i) n x) x (space i) := by
  have hc : Continuous (fun y : Sobolev.Domain d => (x.1,y)) := continuous_const.prodMk continuous_id
  have hn := (h.lapse x.1).contDiffAt ((h.isOpen.preimage hc).mem_nhds
    (show x.2 ∈ (fun y => (x.1,y)) ⁻¹' O from hx))
  rw [space,Parameter.part_space,Parameter.line_space_iff]
  exact (hn.differentiableAt (by simp)).lineDifferentiableAt.hasLineDerivAt

/-- Differentiate the velocity in a spatial direction using only its
identity with nT on an open neighbourhood of the parameter point. -/
theorem D_speed (hg : SmoothMetric I g) (hx : x ∈ O) (i : Fin d) :
    D hg (space i) (velocity E X (time d)) x =
      part (space i) n x • T x + n x • D hg (space i) T x := by
  let χ := chartAt E (X x)
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas _
  have hp : X x ∈ χ.source := mem_chart_source _ _
  have hd := h.joint.contMDiffAt (h.isOpen.mem_nhds hx)
  have hV := velocity_regular h.isOpen h.joint (h.mixed_time i).symm χ hχ x hx hp
  have hT := h.regular (space i) χ hχ x hx hp
  have he : coords χ (velocity E X (time d)) =ᶠ[𝓝 x] fun y => n y • coords χ T y := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    rw [coords,h.speed y hy,map_smul]
    rfl
  apply (Atlas.differential hχ hp).injective
  rw [map_add,map_smul,map_smul,← coords_eq hχ hp (D hg (space i) (velocity E X (time d))),
    ← coords_eq hχ hp T,← coords_eq hχ hp (D hg (space i) T),coords_D_at hg hχ hp hd hV,
    coords_D_at hg hχ hp hd hT,coordinateD,coordinateD,he.eq_of_nhds,
    (part_germ (space i) he).eq_of_nhds,line_smul (h.lapse_diff hx i) hT.has,map_smul,
    smul_add,add_assoc]

end Data
end Curvature.NormalEvolution
