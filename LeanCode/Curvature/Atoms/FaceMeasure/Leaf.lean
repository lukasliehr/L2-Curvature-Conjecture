import Curvature.Atoms.FaceMeasure.Section
import Curvature.Geometry.LocalInverse

/-!
# The section as an embedded surface of the ambient time leaf

Part 16, `st:fb156-1:face-measure`. A projected coordinate map supplies
a smooth local left inverse to the inclusion of any boundaryless leaf,
even one lying entirely in the ambient boundary. It gives the smooth
corestriction of the section inclusion and preserves the induced metric.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms

open Bel.Boundary
local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N V Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]

local notation "D" => 𝓘(ℝ,V)

theorem local_inverse {i : Y → N} (hi : ContMDiff D J ∞ i)
    (hinj : ∀ q, Function.Injective (mfderiv D J i q)) (p : Y) :
    ∃ r : N → Y, ContMDiffAt J D ∞ r (i p) ∧ r ∘ i =ᶠ[𝓝 p] id := by
  let c := extChartAt D p
  let d := extChartAt J (i p)
  have hc : p ∈ c.source := mem_extChartAt_source _
  have hd : i p ∈ d.source := mem_extChartAt_source _
  obtain ⟨f,U,H⟩ := chartExtensions_of_smooth hi _ _ _ hc hd
  have hf : Function.Injective (fderiv ℝ f (c p)) := by
    intro u v
    obtain ⟨u,rfl⟩ := (chartD_invertible D hc).surjective u
    obtain ⟨v,rfl⟩ := (chartD_invertible D hc).surjective v
    intro he
    rw [H.deriv hc H.mem (hi.mdifferentiable (by simp) p),
      H.deriv hc H.mem (hi.mdifferentiable (by simp) p)] at he
    exact congrArg _ (hinj p ((chartD_invertible J hd).injective he))
  obtain ⟨P,hP⟩ := (fderiv ℝ f (c p)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  let L := P.toContinuousLinearMap
  have hL : fderiv ℝ (L ∘ f) (c p) = (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap := by
    rw [(L.hasFDerivAt.comp _ ((H.smooth.contDiffAt
      (H.isOpen.mem_nhds H.mem)).differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hP v
  obtain ⟨e,he,hm,hs,_,hsm⟩ := smoothLocalInverse H.isOpen H.mem
    (L.contDiff.comp_contDiffOn H.smooth) (by simp) hL
  let r := c.symm ∘ e.symm ∘ L ∘ d
  have hv : L (d (i p)) = e (c p) := by
    rw [he, Function.comp_apply, H.agrees _ hc H.mem]
  have h1 : ContMDiffAt J D ∞ (L ∘ d) (i p) :=
    L.contDiff.contMDiff.contMDiffAt.comp _ contMDiffAt_extChartAt
  have h2 : ContMDiffAt D D ∞ e.symm (L (d (i p))) :=
    (hsm.contDiffAt (e.open_target.mem_nhds (hv.symm ▸ e.map_source hm))).contMDiffAt
  have h3 : ContMDiffAt D D ∞ c.symm (e.symm (L (d (i p)))) := by
    rw [hv, e.left_inv hm]
    exact (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (c.map_source hc))
  have h4 : ContMDiffAt J D ∞ (e.symm ∘ L ∘ d) (i p) := h2.comp (i p) h1
  refine ⟨r,h3.comp (i p) h4,?_⟩
  filter_upwards [extChartAt_source_mem_nhds' hc,
    (continuousAt_extChartAt' hc).preimage_mem_nhds (e.open_source.mem_nhds hm)] with q hq hU
  have hx : L (d (i q)) = e (c q) := by
    rw [he, Function.comp_apply, H.agrees _ hq (hs hU)]
  change c.symm (e.symm (L (d (i q)))) = q
  rw [hx, e.left_inv hU, c.left_inv hq]

namespace NullFace

variable {g : BilinearField J N} {t : N → ℝ} {a b : ℝ} {j : M → N}
    (h : NullFace J g t a b j) [IsManifold (𝓡∂ 3) ∞ M]
    {s : ℝ} {i : Y → N}

local notation "P" => Section (t ∘ j) s
local notation "ι" => (Subtype.val : P → M)

include h

theorem in_leaf (hi : ContMDiff D J ∞ i) (he : Topology.IsEmbedding i)
    (hinj : ∀ q, Function.Injective (mfderiv D J i q))
    (hr : range i = {q | t q = s}) :
    letI := (h.charts s).charted
    ∃ k : P → Y, i ∘ k = j ∘ ι ∧ Topology.IsEmbedding k ∧ ContMDiff S D ∞ k ∧
      (∀ q, Function.Injective (mfderiv S D k q)) ∧
      range k = i ⁻¹' range j ∧
      inducedField S D k (inducedField D J i g) = inducedField S J (j ∘ ι) g := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  have hq (q : P) : ∃ y, i y = j q.val := hr.ge q.property
  choose k hk using hq
  have heq : i ∘ k = j ∘ ι := funext hk
  have hc : Continuous k := he.continuous_iff.mpr (heq.symm ▸ (h.section_smooth s).continuous)
  have hs : ContMDiff S D ∞ k := by
    intro q
    obtain ⟨r,hR,hri⟩ := local_inverse hi hinj (k q)
    have H : ContMDiff S J ∞ (i ∘ k) := heq.symm ▸ h.section_smooth s
    apply (hR.comp q (H q)).congr_of_eventuallyEq
    exact (hc.continuousAt.eventually hri).mono fun _ hz => hz.symm
  have hd (q : P) : mfderiv S J (j ∘ ι) q =
      (mfderiv D J i (k q)).comp (mfderiv S D k q) := by
    rw [← heq, mfderiv_comp q (hi.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _)]
  refine ⟨k, heq, Topology.IsEmbedding.of_comp hc he.continuous (heq.symm ▸ h.section_embedding s),
    hs, fun q => ?_, ?_, ?_⟩
  · have H := h.section_immersion s q
    rw [hd q] at H
    exact fun _ _ e => H (congrArg (mfderiv D J i (k q)) e)
  · ext y
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q.val, (hk q).symm⟩
    · rintro ⟨x,hx⟩
      have hxy : t (j x) = s := by rw [hx]; exact hr.le (mem_range_self _)
      exact ⟨⟨x,hxy⟩, he.injective ((hk ⟨x,hxy⟩).trans hx)⟩
  · funext q
    ext u v
    rw [inducedField_apply, inducedField_apply, inducedField_apply, hd]
    exact congrArg (fun z => g z
      (mfderiv D J i (k q) (mfderiv S D k q u))
      (mfderiv D J i (k q) (mfderiv S D k q v))) (hk q)

end NullFace
end Curvature.Atoms
