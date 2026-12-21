import Curvature.Cartan.Slab
import Curvature.Measure.Coarea.NullMeasures

/-!
# Ambient geometry on the open part of a cut

For st:cartan-wave:represented, keep each original embedded leaf and
restrict only the base of the spacetime. The inclusion acts identically
on tangent spaces in the induced charts.
-/

open Filter Module Set MeasureTheory IsManifold Manifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

namespace CutCoarea

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    (U : Opens M)

def metric (g : BilinearField I M) : BilinearField I U := fun p => g p.val

omit [FiniteDimensional ℝ E] in
theorem inclusion_deriv (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (p : U) :
    mfderiv I I (Subtype.val : U → M) p = ContinuousLinearMap.id ℝ _ := by
  have hd := (contMDiff_subtype_val (I := I) (U := U) (n := ∞) p).mdifferentiableAt (by simp)
  have he : (extChartAt I p.val) ∘ (Subtype.val : U → M) = (extChartAt I p : U → E) := rfl
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p.val) p.val :=
    mdifferentiableAt_extChartAt (mem_chart_source H p.val)
  have H := mfderiv_comp p hc hd
  rw [he,mfderiv_extChartAt_self,mfderiv_extChartAt_self] at H
  exact H.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem extensions (ha : HasChartExtensions I I (id : M → M)) :
    HasChartExtensions I I (Subtype.val : U → M) := by
  intro p a c hp hc
  have hx : p.val ∈ (extChartAt I a.val).source := by
    rw [extChartAt_source,Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source] at hp
    rwa [extChartAt_source]
  obtain ⟨f,V,H⟩ := ha p.val a.val c hx hc
  have hs (q : U) (hq : q ∈ (extChartAt I a).source) : q.val ∈ (extChartAt I a.val).source := by
    rw [extChartAt_source,Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source] at hq
    rwa [extChartAt_source]
  exact ⟨f,V,H.isOpen,H.mem,H.smooth,fun q hq hz => H.mapsTo _ (hs q hq) hz,
    fun q hq hz => H.agrees _ (hs q hq) hz⟩

theorem metric_lorentz (ha : HasChartExtensions I I (id : M → M)) (hg : IsLorentzian I g) :
    IsLorentzian I (metric U g) := by
  have he : inducedField I I (Subtype.val : U → M) g = metric U g := by
    funext p
    ext v w
    rw [inducedField_apply,inclusion_deriv]
    rfl
  refine ⟨?_,hg.dim,fun x => hg.frame x.val⟩
  rw [← he]
  apply smooth_inducedField hg.toSmoothMetric
    (contMDiff_subtype_val.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) (extensions U ha)
  rw [he]
  exact fun p => hg.nondegenerate p.val

omit [FiniteDimensional ℝ E] in
theorem deriv_restrict {u : M → ℝ} (p : U) (hu : MDifferentiableAt I R u p.val) :
    mvfderiv I (u ∘ (Subtype.val : U → M)) p = mvfderiv I u p.val := by
  have hd := mfderiv_comp p hu ((contMDiff_subtype_val (I := I)
    (U := U) (n := ∞) p).mdifferentiableAt (by simp))
  rw [inclusion_deriv] at hd
  exact hd

omit [FiniteDimensional ℝ E] in
theorem scalar_restrict {u : M → ℝ} (hU : (U : Set M) ⊆ I.interior M)
    (hu : ContMDiffOn I R ∞ u U) :
    SmoothScalar I (u ∘ (Subtype.val : U → M)) := by
  have hf : ContMDiff I R ∞ (u ∘ (Subtype.val : U → M)) :=
    fun p => contMDiffAt_subtype_iff.mpr (hu.contMDiffAt (U.isOpen.mem_nhds p.property))
  intro p a hp
  have hi : I.IsInteriorPoint p := I.isInteriorPoint_iff_isInteriorPoint_val.mpr (hU p.property)
  have hm : extChartAt I a p ∈ interior (extChartAt I a).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := I) (by simp : (∞ : ℕ∞ω) ≠ 0)
      (chart_mem_atlas H a) (by rwa [← extChartAt_source I])).mp hi
  refine ⟨(u ∘ Subtype.val) ∘ (extChartAt I a).symm, interior (extChartAt I a).target,
    isOpen_interior,hm,?_,fun q hq _ => congrArg (u ∘ Subtype.val) ((extChartAt I a).left_inv hq)⟩
  exact contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
    ((contMDiffOn_extChartAt_symm _).mono interior_subset))

end CutCoarea
end Curvature.Cartan
