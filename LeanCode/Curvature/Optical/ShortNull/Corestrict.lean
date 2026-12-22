import Curvature.Geometry.Ambient
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth maps into embedded surfaces

For `st:short-null:setting`. An immersion has a smooth local left inverse, so a
continuous map into the source is smooth as soon as its composition with the
immersion is. This gives the transition between two charts of the same embedded
surface. The entries of a pulled back metric are smooth, also at the time caps.
-/

open Filter Set Manifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull

variable {F E H N S B K L : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ,F) ∞ S]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace K] {A : ModelWithCorners ℝ B K}
    [TopologicalSpace L] [ChartedSpace K L]

private theorem flat_left_inverse {j : F → N} {y : F} (hj : ContMDiffAt 𝓘(ℝ,F) I ∞ j y)
    (hi : Function.Injective (mfderiv 𝓘(ℝ,F) I j y)) :
    ∃ r : N → F, ContMDiffAt I 𝓘(ℝ,F) ∞ r (j y) ∧ ∀ᶠ x in 𝓝 y, r (j x) = x := by
  let φ := extChartAt I (j y)
  have hφ : ContMDiffAt I 𝓘(ℝ,E) ∞ φ (j y) := contMDiffAt_extChartAt
  have hu : ContDiffAt ℝ ∞ (φ ∘ j) y := (hφ.comp y hj).contDiffAt
  have hd : fderiv ℝ (φ ∘ j) y = (chartD I (j y) (j y)).comp (mfderiv 𝓘(ℝ,F) I j y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y (hφ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hn : Function.Injective (fderiv ℝ (φ ∘ j) y) := by
    rw [hd]
    exact (chartD_invertible I (mem_extChartAt_source (j y))).injective.comp hi
  obtain ⟨P,hP⟩ := (fderiv ℝ (φ ∘ j) y).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hn)
  let Q : E →L[ℝ] F := LinearMap.toContinuousLinearMap P
  have hw : ContDiffAt ℝ ∞ (Q ∘ (φ ∘ j)) y := Q.contDiff.contDiffAt.comp y hu
  have hw' : HasFDerivAt (Q ∘ (φ ∘ j)) ((ContinuousLinearEquiv.refl ℝ F : F ≃L[ℝ] F) : F →L[ℝ] F)
      y := by
    have h := Q.hasFDerivAt.comp y (hu.differentiableAt (by simp)).hasFDerivAt
    convert h using 1
    ext v
    exact (LinearMap.congr_fun hP v).symm
  refine ⟨hw.localInverse hw' (by simp) ∘ Q ∘ φ,?_,?_⟩
  · have h₁ : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (hw.localInverse hw' (by simp)) (Q (φ (j y))) :=
      (hw.to_localInverse hw' (by simp)).contMDiffAt
    exact h₁.comp (j y) (Q.contDiff.contMDiff.contMDiffAt.comp (j y) hφ)
  · exact (hw.hasStrictFDerivAt' hw' (by simp)).eventually_left_inverse

/-- An immersion has a smooth local left inverse at every point. -/
theorem left_inverse {j : S → N} {y : S} (hj : ContMDiffAt 𝓘(ℝ,F) I ∞ j y)
    (hi : Function.Injective (mfderiv 𝓘(ℝ,F) I j y)) :
    ∃ r : N → S, ContMDiffAt I 𝓘(ℝ,F) ∞ r (j y) ∧ ∀ᶠ x in 𝓝 y, r (j x) = x := by
  let c := chartAt F y
  have hy : y ∈ c.source := mem_chart_source F y
  have ht : c y ∈ c.target := c.map_source hy
  have he : c.symm (c y) = y := c.left_inv hy
  have hc : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c.symm (c y) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,F)) (n := ∞) (x := y)).contMDiffAt
      (c.open_target.mem_nhds ht)
  have hc' : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c y :=
    (contMDiffOn_chart (I := 𝓘(ℝ,F)) (n := ∞) (x := y)).contMDiffAt (c.open_source.mem_nhds hy)
  have hj' : ContMDiffAt 𝓘(ℝ,F) I ∞ j (c.symm (c y)) := he.symm ▸ hj
  have hn : Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c.symm (c y)) := by
    have h : (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c (c.symm (c y))).comp
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) c.symm (c y)) = .id ℝ _ := by
      rw [← mfderiv_comp (c y) ((he.symm ▸ hc').mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp)),
        (show c ∘ c.symm =ᶠ[𝓝 (c y)] id from (c.open_target.eventually_mem ht).mono
          fun _ hx => c.right_inv hx).mfderiv_eq,mfderiv_id]
    exact Function.LeftInverse.injective fun v => DFunLike.congr_fun h v
  have hm : Function.Injective (mfderiv 𝓘(ℝ,F) I (j ∘ c.symm) (c y)) := by
    rw [mfderiv_comp (c y) (hj'.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
    exact (show Function.Injective (mfderiv 𝓘(ℝ,F) I j (c.symm (c y))) from he.symm ▸ hi).comp hn
  obtain ⟨r,hr,hl⟩ := flat_left_inverse (hj'.comp (c y) hc) hm
  have hrj : r (j y) = c y := by
    have h := hl.self_of_nhds
    rwa [Function.comp_apply,he] at h
  refine ⟨c.symm ∘ r,?_,?_⟩
  · have hr' : ContMDiffAt I 𝓘(ℝ,F) ∞ r (j y) := by
      have h := hr
      rwa [Function.comp_apply,he] at h
    exact ContMDiffAt.comp (j y) (show ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c.symm (r (j y)) from
      hrj.symm ▸ hc) hr'
  · filter_upwards [c.open_source.mem_nhds hy,hc'.continuousAt.eventually hl] with x hx h
    rw [Function.comp_apply,c.left_inv hx] at h
    rw [Function.comp_apply,h,c.left_inv hx]

/-- A continuous map is smooth when its composition with an immersion is smooth. -/
theorem corestrict {f : L → S} {s : Set L} {x : L} {j : S → N}
    (hj : ContMDiffAt 𝓘(ℝ,F) I ∞ j (f x)) (hi : Function.Injective (mfderiv 𝓘(ℝ,F) I j (f x)))
    (hc : ContinuousWithinAt f s x) (hf : ContMDiffWithinAt A I ∞ (j ∘ f) s x) :
    ContMDiffWithinAt A 𝓘(ℝ,F) ∞ f s x := by
  obtain ⟨r,hr,he⟩ := left_inverse hj hi
  exact (hr.comp_contMDiffWithinAt x hf).congr_of_eventuallyEq
    ((hc.eventually he).mono fun _ h => h.symm) he.self_of_nhds.symm

section Reparametrization

variable {F' S' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [TopologicalSpace S'] [ChartedSpace F' S'] [IsManifold 𝓘(ℝ,F') ∞ S']
    {j : S → N} {j' : S' → N}

/-- A smooth map with values in the image of a smooth embedding lifts to a smooth map. -/
theorem exists_lift {f : L → N} (hf : ContMDiff A I ∞ f) (hj : ContMDiff 𝓘(ℝ,F) I ∞ j)
    (he : Topology.IsEmbedding j) (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,F) I j x))
    (hr : range f ⊆ range j) : ∃ h : L → S, ContMDiff A 𝓘(ℝ,F) ∞ h ∧ ∀ x, j (h x) = f x := by
  choose h hh using fun x => hr (mem_range_self x)
  have hc : j ∘ h = f := funext hh
  refine ⟨h,fun x => ?_,hh⟩
  exact corestrict (hj _) (hi _) (he.continuous_iff.mpr (hc ▸ hf.continuous)).continuousWithinAt
    (hc.symm ▸ hf x)

/-- Two smooth embeddings with the same image differ by a diffeomorphism. -/
theorem exists_reparam (hj : ContMDiff 𝓘(ℝ,F) I ∞ j) (he : Topology.IsEmbedding j)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,F) I j x))
    (hj' : ContMDiff 𝓘(ℝ,F') I ∞ j') (he' : Topology.IsEmbedding j')
    (hi' : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,F') I j' x)) (hr : range j = range j') :
    ∃ φ : Diffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F') S S' ∞, ∀ x, j' (φ x) = j x := by
  obtain ⟨f,hf,h⟩ := exists_lift hj hj' he' hi' hr.le
  obtain ⟨f',hf',h'⟩ := exists_lift hj' hj he hi hr.ge
  exact ⟨⟨⟨f,f',fun x => he.injective ((h' _).trans (h x)),
    fun y => he'.injective ((h _).trans (h' y))⟩,hf,hf'⟩,h⟩

end Reparametrization

/-- The components of a pulled back metric are smooth up to the boundary of the domain. -/
theorem pull_smooth {g : BilinearField I N} (hg : SmoothMetric I g) {D : Set F}
    (hD : UniqueDiffOn ℝ D) {ψ : F → N} (hψ : ContMDiffOn 𝓘(ℝ,F) I ∞ ψ D) :
    ContDiffOn ℝ ∞ (fun z => pullForm (mfderivWithin 𝓘(ℝ,F) I ψ D z) (g (ψ z))) D := by
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => fun z hz => ?_
  obtain ⟨G,U,hG⟩ := hg.local_extension (ψ z) (ψ z) (mem_extChartAt_source _)
  let φ := extChartAt I (ψ z)
  have hs : ∀ᶠ y in 𝓝[D] z, ψ y ∈ φ.source :=
    (hψ.continuousOn z hz).eventually (extChartAt_source_mem_nhds (ψ z))
  have hu : ContDiffWithinAt ℝ ∞ (φ ∘ ψ) D z :=
    ((contMDiffAt_extChartAt (I := I) (x := ψ z)).comp_contMDiffWithinAt z
      (hψ z hz)).contDiffWithinAt
  have hd : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ (φ ∘ ψ) D) D z :=
    hu.fderivWithin_right hD (m := ∞) (by simp) hz
  have hGu : ContDiffWithinAt ℝ ∞ (G ∘ φ ∘ ψ) D z :=
    (hG.metric.smooth.contDiffAt (hG.metric.isOpen.mem_nhds hG.mem)).comp_contDiffWithinAt z hu
  have hv (v : F) : ContDiffWithinAt ℝ ∞ (fun y => fderivWithin ℝ (φ ∘ ψ) D y v) D z :=
    hd.clm_apply contDiffWithinAt_const
  refine ((hGu.clm_apply (hv v)).clm_apply (hv w)).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [self_mem_nhdsWithin,hs,
    hu.continuousWithinAt.eventually (hG.metric.isOpen.mem_nhds hG.mem)] with y hy hm hU
  have he : fderivWithin ℝ (φ ∘ ψ) D y =
      (chartD I (ψ z) (ψ y)).comp (mfderivWithin 𝓘(ℝ,F) I ψ D y) := by
    rw [← mfderivWithin_eq_fderivWithin]
    exact mfderiv_comp_mfderivWithin y
      (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I]))
      ((hψ y hy).mdifferentiableWithinAt (by simp)) (hD y hy).uniqueMDiffWithinAt
  change g (ψ y) (mfderivWithin 𝓘(ℝ,F) I ψ D y v) (mfderivWithin 𝓘(ℝ,F) I ψ D y w) =
    G (φ (ψ y)) (fderivWithin ℝ (φ ∘ ψ) D y v) (fderivWithin ℝ (φ ∘ ψ) D y w)
  rw [he]
  exact (hG.eval hm hU _ _).symm

end Curvature.Optical.ShortNull
