import Curvature.Atoms.WeakRegular.Along.Connection
import Curvature.Atoms.WeakRegular.Along.Pair

/-!
# Differentiating a vector specified only along the hypersurface

For `st:strategyoftheproof:weakly-regular`, differentiate the
coordinate change on the image of the face. The second derivative
of the change is evaluated on the pushed direction and on the
given ambient vector, which need not be tangent to the face.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace.Overlap

open Bel.Boundary
local notation "A" => 𝓡∂ 3

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {j : M → N}
    {r q : N} {p : M}

local notation "B" => 𝓘(ℝ,F)
local notation "L" => 𝓘(ℝ,F →L[ℝ] F)

private theorem deriv_apply {Z : M → F →L[ℝ] F} {Y : M → F}
    (hZ : MDifferentiableAt A L Z p) (hY : MDifferentiableAt A B Y p)
    (v : TangentSpace A p) :
    mfderiv A B (fun z => Z z (Y z)) p v =
      Z p (mvfderiv A Y p v) + mvfderiv A Z p v (Y p) := by
  let c := extChartAt A p
  have hd : DifferentiableWithinAt ℝ (Z ∘ c.symm) (range A) (c p) := by
    simpa only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp] using! ((mdifferentiableAt_iff _ _).mp hZ).2
  have hv : DifferentiableWithinAt ℝ (Y ∘ c.symm) (range A) (c p) := by
    simpa only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp] using! ((mdifferentiableAt_iff _ _).mp hY).2
  have hh := DFunLike.congr_fun
    (fderivWithin_clm_apply ((A).uniqueDiffWithinAt_image) hd hv) v
  have he : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
  unfold mvfderiv
  rw [(hZ.clm_apply hY).mfderiv,hZ.mfderiv,hY.mfderiv]
  change fderivWithin ℝ (fun y => Z (c.symm y) (Y (c.symm y))) (range A) (c p) v =
    Z (c.symm (c p)) (fderivWithin ℝ (Y ∘ c.symm) (range A) (c p) v) +
      fderivWithin ℝ (Z ∘ c.symm) (range A) (c p) v (Y (c.symm (c p))) at hh
  rw [he] at hh
  simpa only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp] using! hh

variable [IsManifold J ∞ N]

theorem deriv_matrix (hj : MDifferentiableAt A J j p)
    (hr : j p ∈ (extChartAt J r).source) (hq : j p ∈ (extChartAt J q).source)
    (v : TangentSpace A p) :
    let Z := D J r q ∘ extChartAt J r ∘ j
    MDifferentiableAt A L Z p ∧
      mvfderiv A Z p v = fderivWithin ℝ (D J r q) (domain J r q) (extChartAt J r (j p))
        (chartD J r (j p) (mfderiv A J j p v)) := by
  intro Z
  let S := j ⁻¹' ((extChartAt J r).source ∩ (extChartAt J q).source)
  have hn : S ∈ 𝓝 p := hj.continuousAt.preimage_mem_nhds
    (inter_mem (extChartAt_source_mem_nhds' hr) (extChartAt_source_mem_nhds' hq))

  have hd : MDifferentiableAt J B (extChartAt J r) (j p) :=
    mdifferentiableAt_extChartAt ((extChartAt_source (I := J) r).le hr)
  have hm : MapsTo (extChartAt J r ∘ j) S (domain J r q) := fun _ hz => mem hz.1 hz.2
  have hf := ((smooth_D J r q).differentiableOn (by simp) _ (mem hr hq)).mdifferentiableWithinAt
  have H := hf.hasMFDerivWithinAt.comp p
    (hd.comp p hj).hasMFDerivAt.hasMFDerivWithinAt hm
  have H' := H.hasMFDerivAt hn
  refine ⟨H'.mdifferentiableAt,?_⟩
  have hh := H'.mfderiv
  rw [mfderivWithin_eq_fderivWithin,mfderiv_comp _ hd hj] at hh
  exact DFunLike.congr_fun hh v

theorem deriv_components (hj : MDifferentiableAt A J j p)
    (hr : j p ∈ (extChartAt J r).source) (hq : j p ∈ (extChartAt J q).source)
    {Y : Along J j} (hY : MDifferentiableAt A B (fun z => chartD J r (j z) (Y z)) p)
    (v : TangentSpace A p) :
    let x := extChartAt J r (j p)
    mfderiv A B (fun z => chartD J q (j z) (Y z)) p v =
      D J r q x (mfderiv A B (fun z => chartD J r (j z) (Y z)) p v) +
      fderivWithin ℝ (D J r q) (domain J r q) x
        (chartD J r (j p) (mfderiv A J j p v)) (chartD J r (j p) (Y p)) := by
  intro x
  let Z := D J r q ∘ extChartAt J r ∘ j
  have he : (fun z => chartD J q (j z) (Y z)) =ᶠ[𝓝 p]
      (fun z => Z z (chartD J r (j z) (Y z))) := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hr),
      hj.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hq)] with z hz hz'
    exact (differential hz hz' (Y z)).symm
  obtain ⟨hd,hv⟩ := deriv_matrix hj hr hq v
  rw [he.mfderiv_eq (I := A) (I' := B)]
  have H := deriv_apply hd hY v
  rw [hv] at H
  exact H

end Curvature.Atoms.NullFace.Overlap
