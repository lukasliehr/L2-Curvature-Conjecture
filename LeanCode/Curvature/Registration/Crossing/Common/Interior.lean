import Curvature.Registration.Graph
import Curvature.Registration.CompactInverse

/-!
# Inverse theorem at an interior point of the physical slab

For `sc:registration:crossing-cap`, the ambient manifold can have
boundary. At an interior point one can restrict the extended chart
to the open interior of its target and use the ordinary derivative.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private def interiorChart (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (p : M) :
    PartialDiffeomorph 𝓘(ℝ,E) I E M ∞ where
  __ := (extChartAt I p).symm.restr (interior (extChartAt I p).target)
  open_source := by
    change IsOpen ((extChartAt I p).target ∩ interior (extChartAt I p).target)
    rw [inter_eq_self_of_subset_right interior_subset]
    exact isOpen_interior
  open_target := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) isOpen_interior
  contMDiffOn_toFun := (contMDiffOn_extChartAt_symm p).mono inter_subset_left
  contMDiffOn_invFun := contMDiffOn_extChartAt.mono
    (fun _ hx => (extChartAt_source (I := I) p).subset hx.1)

theorem interior_local_inverse [FiniteDimensional ℝ E] {p : M} {f : M → F}
    (hp : I.IsInteriorPoint p) (hf : ContMDiff I 𝓘(ℝ,F) ∞ f)
    (hd : (mfderiv I 𝓘(ℝ,F) f p).IsInvertible) :
    IsLocalDiffeomorphAt I 𝓘(ℝ,F) ∞ f p := by
  let c := extChartAt I p
  let g := f ∘ c.symm
  have hm : c p ∈ interior c.target := I.isInteriorPoint_iff.mp hp
  have hg : ContDiffOn ℝ ∞ g (interior c.target) :=
    (contMDiffOn_iff_contDiffOn.mp
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))).mono interior_subset
  have hj : Function.Bijective (fderiv ℝ g (c p)) := by
    rw [((hf p).mdifferentiableAt (by simp)).mfderiv,
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)] at hd
    simpa only [writtenInExtChartAt,extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe,Function.id_comp] using! hd.bijective
  let L := LinearEquiv.ofBijective (fderiv ℝ g (c p)).toLinearMap hj
  obtain ⟨e,he,hp',_,he₁,he₂⟩ :=
    smoothLocalInverse_of_linearEquiv isOpen_interior hm hg (by simp) (L := L) rfl
  let φ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞ :=
    { __ := e
      contMDiffOn_toFun := he₁.contMDiffOn
      contMDiffOn_invFun := he₂.contMDiffOn }
  refine ⟨(interiorChart I p).symm.trans φ,⟨⟨mem_extChartAt_source p,hm⟩,hp'⟩,?_⟩
  intro q hq
  change f q = e (c q)
  rw [he,show g (c q) = f q from congrArg f (c.left_inv hq.1.1)]

end Curvature.Registration
