import Curvature.Bel.LevelCoordinate.Axis
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# A regular level coordinate

Lemma 19.21 (`st:fm021-2:level-coordinate`). At an interior point
apply the Euclidean theorem to the coordinate expression of the scalar.
Each level is represented by a smooth embedded slice. The nullity
statement in `coordinate` uses the Haar measure of a proper linear
subspace and the smooth inverse, also in dimension one.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.LevelCoordinate

open Sobolev (Domain)
local notation "R" => 𝓘(ℝ,ℝ)

variable {n : ℕ} {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (Domain (n+1)) H}
    {p : M} {f : M → ℝ} {U : Set M}

local notation "A" => 𝓘(ℝ,Domain (n+1))

theorem in_chart (c : OpenPartialHomeomorph M (Domain (n+1)))
    (hc : ContMDiffOn I A ∞ c c.source) (hi : ContMDiffOn A I ∞ c.symm c.target)
    (hp : p ∈ c.source) (ho : IsOpen U) (hu : p ∈ U) (hf : ContMDiffOn I R ∞ f U)
    (hn : mfderiv I R f p ≠ 0) :
    ∃ C : Chart I (Domain n) p U f, ∀ t,
      volume (c '' {x ∈ C.e.source | f x = t}) = 0 := by
  let V := c.target ∩ c.symm ⁻¹' U
  have hv : IsOpen V := c.symm.continuousOn.isOpen_inter_preimage c.open_target ho
  have hm : c p ∈ V := ⟨c.map_source hp,by rwa [mem_preimage,c.left_inv hp]⟩
  have hg : ContDiffOn ℝ ∞ (f ∘ c.symm) V := contMDiffOn_iff_contDiffOn.mp
    (hf.comp (hi.mono inter_subset_left) inter_subset_right)
  have hd : fderiv ℝ (f ∘ c.symm) (c p) ≠ 0 := by
    intro hz
    have he : (f ∘ c.symm) ∘ c =ᶠ[𝓝 p] f :=
      (c.open_source.eventually_mem hp).mono fun _ hx => congrArg f (c.left_inv hx)
    have h := he.mfderiv_eq (I := I) (I' := R)
    rw [mfderiv_comp _ ((hg.contDiffAt (hv.mem_nhds hm)).differentiableAt
      (by simp)).mdifferentiableAt
      ((hc.contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,hz] at h
    exact hn (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h.symm v)
  obtain ⟨_,C,_,hnull⟩ := coordinate hv hm hg hd
  let e := c.trans C.e
  have ht : e.target = C.e.target :=
    inter_eq_left.mpr fun _ hy => (C.sub (C.e.map_target hy)).1
  have he (x) (hx : x ∈ e.source) : (e x).1 = f x :=
    (C.first _ hx.2).trans (congrArg f (c.left_inv hx.1))
  refine ⟨⟨e,C.a,C.b,C.Y,C.openY,⟨hp,C.mem⟩,?_,ht.trans C.target,?_,?_,he⟩,fun t => ?_⟩
  · intro x hx
    have hh := (C.sub hx.2).2
    change c.symm (c x) ∈ U at hh
    rwa [c.left_inv hx.1] at hh
  · exact C.smooth.comp (hc.mono inter_subset_left) inter_subset_right
  · exact hi.comp (C.inverse.mono inter_subset_left) inter_subset_right
  · apply measure_mono_null _ (hnull t)
    rintro _ ⟨x,⟨hx,hxt⟩,rfl⟩
    exact ⟨hx.2,(congrArg f (c.left_inv hx.1)).trans hxt⟩

private def interiorPatch (I : ModelWithCorners ℝ (Domain (n+1)) H)
    [IsManifold I ∞ M] (p : M) : PartialDiffeomorph A I (Domain (n+1)) M ∞ where
  __ := (extChartAt I p).symm.restr (interior (extChartAt I p).target)
  open_source := by
    change IsOpen ((extChartAt I p).target ∩ interior (extChartAt I p).target)
    rw [inter_eq_right.mpr interior_subset]
    exact isOpen_interior
  open_target := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) isOpen_interior
  contMDiffOn_toFun := (contMDiffOn_extChartAt_symm p).mono inter_subset_left
  contMDiffOn_invFun := contMDiffOn_extChartAt.mono
    (fun _ hx => (extChartAt_source (I := I) p).subset hx.1)

theorem manifold [IsManifold I ∞ M] (hp : I.IsInteriorPoint p)
    (ho : IsOpen U) (hu : p ∈ U) (hf : ContMDiffOn I R ∞ f U)
    (hn : mfderiv I R f p ≠ 0) :
    ∃ C : Chart I (Domain n) p U f, ∀ t,
      volume ((extChartAt I p) '' {x ∈ C.e.source | f x = t}) = 0 :=
  in_chart (interiorPatch I p).symm.toOpenPartialHomeomorph
    (interiorPatch I p).contMDiffOn_invFun (interiorPatch I p).contMDiffOn_toFun
    ⟨mem_extChartAt_source p,I.isInteriorPoint_iff.mp hp⟩ ho hu hf hn

end Curvature.Bel.LevelCoordinate
