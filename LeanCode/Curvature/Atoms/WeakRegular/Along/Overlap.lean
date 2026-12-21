import Curvature.Geometry.Connection
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# An ambient change of chart on its proper overlap

For `st:strategyoftheproof:weakly-regular`, the overlap is taken
inside the first extended chart target. The ambient boundary is
allowed. Its differential is determined there, and every point of
the overlap is accumulated by interior points.
-/

open Filter Set Module IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace.Overlap

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    (J : ModelWithCorners ℝ F K) (r q : N)

local notation "B" => 𝓘(ℝ,F)

def domain := (extChartAt J r).target ∩ (extChartAt J r).symm ⁻¹' (extChartAt J q).source

def change := extChartAt J q ∘ (extChartAt J r).symm

def D := fderivWithin ℝ (change J r q) (domain J r q)

variable {J r q} {y : F} {p : N}

theorem mem (hr : p ∈ (extChartAt J r).source) (hq : p ∈ (extChartAt J q).source) :
    extChartAt J r p ∈ domain J r q :=
  ⟨(extChartAt J r).map_source hr,by rwa [mem_preimage,(extChartAt J r).left_inv hr]⟩

theorem apply (hr : p ∈ (extChartAt J r).source) (q : N) :
    change J r q (extChartAt J r p) = extChartAt J q p := by
  rw [change,Function.comp_apply,(extChartAt J r).left_inv hr]

theorem relative (hy : y ∈ domain J r q) : domain J r q ∈ 𝓝[(extChartAt J r).target] y :=
  inter_mem self_mem_nhdsWithin ((continuousOn_extChartAt_symm r y hy.1).preimage_mem_nhdsWithin
    ((isOpen_extChartAt_source q).mem_nhds hy.2))

theorem closure_interior (hy : y ∈ domain J r q) : y ∈ closure (interior (domain J r q)) := by
  obtain ⟨U,hu,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (relative hy)
  have he := extChartAt_target_subset_closure_interior (I := J) (x := r) hy.1
  apply mem_closure_iff_nhds.mpr
  intro V hv
  obtain ⟨z,⟨hz,hU⟩,ht⟩ := mem_closure_iff_nhds.mp he _
    (inter_mem hv (interior_mem_nhds.mpr hu))
  exact ⟨z,hz,interior_mono hsub (by rw [interior_inter]; exact ⟨hU,ht⟩)⟩

theorem unique (J : ModelWithCorners ℝ F K) (r q : N) : UniqueDiffOn ℝ (domain J r q) :=
  fun y hy => (uniqueDiffOn_extChartAt_target r y hy.1).inter'
    (mem_of_superset (relative hy) inter_subset_right)

variable [IsManifold J ∞ N]

theorem smooth (J : ModelWithCorners ℝ F K) [IsManifold J ∞ N] (r q : N) :
    ContDiffOn ℝ ∞ (change J r q) (domain J r q) :=
  contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extChartAt.comp
    ((contMDiffOn_extChartAt_symm r).mono inter_subset_left)
    (fun _ hz => (extChartAt_source (I := J) q).le hz.2))

theorem smooth_D (J : ModelWithCorners ℝ F K) [IsManifold J ∞ N] (r q : N) :
    ContDiffOn ℝ ∞ (D J r q) (domain J r q) :=
  (smooth J r q).fderivWithin (unique J r q) (by simp)

theorem maps (J : ModelWithCorners ℝ F K) (r q : N) :
    MapsTo (extChartAt J r) ((extChartAt J r).source ∩ (extChartAt J q).source) (domain J r q) :=
  fun _ ha => mem ha.1 ha.2

theorem differential (hr : p ∈ (extChartAt J r).source) (hq : p ∈ (extChartAt J q).source)
    (u : TangentSpace J p) :
    D J r q (extChartAt J r p) (chartD J r p u) = chartD J q p u := by
  let S := (extChartAt J r).source ∩ (extChartAt J q).source
  have hn : S ∈ 𝓝 p := inter_mem (extChartAt_source_mem_nhds' hr) (extChartAt_source_mem_nhds' hq)
  have hh : MDifferentiableAt J B (extChartAt J r) p :=
    mdifferentiableAt_extChartAt ((extChartAt_source (I := J) r).le hr)
  have ht := (smooth J r q).differentiableOn (by simp) _ (mem hr hq)
  have hi := mfderivWithin_comp p ht.mdifferentiableWithinAt hh.mdifferentiableWithinAt
    (maps J r q) (((isOpen_extChartAt_source r).inter (isOpen_extChartAt_source q)).uniqueMDiffWithinAt ⟨hr,hq⟩)
  have he : change J r q ∘ extChartAt J r =ᶠ[𝓝 p] extChartAt J q :=
    ((isOpen_extChartAt_source r).eventually_mem hr).mono fun _ hz => apply hz q
  rw [mfderivWithin_of_mem_nhds hn,mfderivWithin_of_mem_nhds hn,
    he.mfderiv_eq (I := J) (I' := B),mfderivWithin_eq_fderivWithin] at hi
  exact DFunLike.congr_fun hi.symm u

theorem bijective (hr : p ∈ (extChartAt J r).source) (hq : p ∈ (extChartAt J q).source) :
    Function.Bijective (D J r q (extChartAt J r p)) := by
  have he : D J r q (extChartAt J r p) ∘ chartD J r p = chartD J q p :=
    funext (differential hr hq)
  have hh : Function.Bijective (D J r q (extChartAt J r p) ∘ chartD J r p) :=
    he.symm ▸ (chartD_invertible J hq).bijective
  refine ⟨?_,hh.2.of_comp⟩
  intro x y heq
  obtain ⟨u,rfl⟩ := (chartD_invertible J hr).surjective x
  obtain ⟨v,rfl⟩ := (chartD_invertible J hr).surjective y
  exact congrArg (chartD J r p) (hh.1 heq)

end Curvature.Atoms.NullFace.Overlap
