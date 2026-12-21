import Curvature.Weighted.Elliptic.Operator
import Curvature.Weighted.Elliptic.Smooth.Coordinate

/-!
# Smoothness of scalar solutions

Lemma 16.27 (`st:weighted-elliptic-b:smooth`). Work on an
arbitrary smooth coordinate neighborhood. Equality of scalar
classes uses the actual Riemannian volume there. No global
weighted estimate or positivity of the potential is needed.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Harmonic (metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {u V : M → ℝ} {c d : OpenPartialHomeomorph M X}

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {f : M → ℝ} (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M)

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
private theorem local_smooth_coord (hc : c ∈ maximalAtlas I ∞ M)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f c.source) :
    ContDiffOn ℝ ∞ (f ∘ c.symm) (target c) :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp (contMDiffOn_symm_of_mem_maximalAtlas hc)
    (fun _ hx => c.map_target hx))

include hc

theorem smooth_solution
    (hV : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ V c.source) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f c.source)
    (hu : LocalSobolev (target c) 2 (u ∘ c.symm))
    (he : Operator.localJ g V u c =ᵐ[volume.restrict c.target] f ∘ c.symm) :
    ∃ v, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ v c.source ∧
      v =ᵐ[(volumeMeasure hg).restrict c.source] u ∧
      (∀ p ∈ c.source, -Harmonic.laplacian hg v p + V p * v p = f p) ∧
      ∀ w, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ w c.source →
        w =ᵐ[(volumeMeasure hg).restrict c.source] u → EqOn w v c.source := by
  have hm := Operator.chart_metric hg hc
  obtain ⟨z,hz,hze,hh,huniq⟩ := hm.smooth_solution (local_smooth_coord hc hV)
    (local_smooth_coord hc hf) hu (hm.ae_iff.mpr he)
  let v := z ∘ c
  have hv : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ v c.source :=
    (contMDiffOn_iff_contDiffOn.mpr hz).comp (contMDiffOn_of_mem_maximalAtlas hc) c.mapsTo
  refine ⟨v,hv,(chart_ae hg hc).mpr ?_,?_,?_⟩
  · filter_upwards [hze,ae_restrict_mem c.open_target.measurableSet] with x hx hx'
    rw [show v (c.symm x) = z x from congrArg z (c.right_inv hx')]
    exact hx
  · intro p hp
    have eq : v ∘ c.symm =ᶠ[𝓝 (c p)] z :=
      (c.open_target.eventually_mem (c.map_source hp)).mono fun x hx => congrArg z (c.right_inv hx)
    have h := hh (c p) (c.map_source hp)
    rw [← Harmonic.laplace_local eq, Harmonic.laplace_chart hg hc hp c.open_source
      (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hp,
      Function.comp_apply,Function.comp_apply,c.left_inv hp] at h
    exact h
  · intro w hw he' p hp
    have he'' : w ∘ c.symm =ᵐ[volume.restrict c.target] u ∘ c.symm :=
      (chart_ae hg hc).mp he'
    have h := huniq _ (local_smooth_coord hc hw) he'' (c.map_source hp)
    rw [Function.comp_apply,c.left_inv hp] at h
    exact h

end Curvature.Weighted.Elliptic
