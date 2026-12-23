import Curvature.Strategy.Bootstrap.Arrays
import Curvature.Atoms.Setting.Slab
import Curvature.Einstein.Cap.Collar.Product
import Curvature.Green.Comparison.Basic
import Curvature.Measure.CoordinateDensity.Differential

/-!
# Labels of the normal product and leaf differentials

For `st:strategyoftheproof:bootstrap`. The label of a point is the starting point of its
flow line in the initial leaf. It is smooth up to both time faces. The length of the
differential of a function on a leaf is computed in the frame, so for a function of the
labels it is a continuous function on the slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u})

/-- The label in the initial leaf of the flow line through a point. -/
def site (p : S.M) : S.Leaf S.zero := (S.maximal.parametrization S.zero).label p

theorem site_X (s : S.J) (z : S.Leaf S.zero) : S.site (S.X (s,z)) = z :=
  (S.maximal.parametrization S.zero).label_map s z

theorem X_site (p : S.M) : S.X (S.t p,S.site p) = p :=
  congrArg Subtype.val
    ((S.maximal.parametrization S.zero).map_label ⟨S.t p,S.maximal.values p⟩ ⟨p,rfl⟩)

theorem site_leaf (s : S.J) (z : S.Leaf s) : S.site z.val = (S.flow s).symm z := by
  obtain ⟨y,rfl⟩ := (S.flow s).surjective z
  exact (S.site_X s y).trans ((S.flow s).symm_apply_apply y).symm

/-- A smooth function of the labels is a smooth scalar on the slab, up to both faces. -/
theorem site_smooth {ψ : S.Leaf S.zero → ℝ} (h : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ ψ) :
    SmoothScalar A₄ (ψ ∘ S.site) := by
  intro p a hp
  let P := S.maximal.product_result S.zero
  let χ := chartAt Harmonic.X (S.site p)
  have hχ : χ ∈ maximalAtlas S₃ ∞ (S.Leaf S.zero) := chart_mem_maximalAtlas _
  obtain ⟨F,U,ho,hm,hF,he⟩ := (P.2.2.2.1 P.1).1 χ hχ p (mem_chart_source _ _) a hp
  have hψ : ContDiffOn ℝ ∞ (ψ ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.mp
      (h.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ))
  have h₂ : ContDiffOn ℝ ∞ (fun z => (F z).2) U := hF.snd
  refine ⟨fun z => ψ (χ.symm (F z).2),U ∩ (fun z => (F z).2) ⁻¹' χ.target,
    h₂.continuousOn.isOpen_inter_preimage ho χ.open_target,⟨hm,?_⟩,
    hψ.comp (h₂.mono inter_subset_left) inter_subset_right,fun q hq hu => ?_⟩
  · obtain ⟨hs,hv⟩ := he p hp hm
    rw [mem_preimage,hv]
    exact χ.map_source hs
  · obtain ⟨hs,hv⟩ := he q hq hu.1
    change ψ (χ.symm (F (extChartAt A₄ a q)).2) = ψ (S.site q)
    rw [hv]
    exact congrArg ψ (χ.left_inv hs)

/-- The differential on a leaf, evaluated on the frame. -/
theorem leaf_differential {φ : S.M → ℝ} (h : MDifferentiable A₄ 𝓘(ℝ,ℝ) φ) (s : S.J)
    (z : S.Leaf s) (i : Fin 3) :
    mvfderiv S₃ (fun z : S.Leaf s => φ z.val) z
      (S.setting.leafFrame (S.maximal.connection_level s) z i) = S.d i.succ φ z.val := by
  let L := S.maximal.connection_level s
  have hc := mfderiv_comp_apply z (h z.val) (L.smooth.mdifferentiable (by simp) z)
    (S.setting.leafFrame L z i)
  refine hc.trans (congrArg (mvfderiv A₄ φ z.val) ?_)
  rw [S.setting.leafFrame_apply L]
  exact S.setting.push_leafE L i z

/-- The length of the differential on a leaf is the length of the spatial derivatives. -/
theorem leaf_length {φ : S.M → ℝ} (h : MDifferentiable A₄ 𝓘(ℝ,ℝ) φ) (s : S.J) (z : S.Leaf s) :
    Green.covectorLength (S.h s) (mvfderiv S₃ fun z : S.Leaf s => φ z.val) z =
      S.len (S.grad fun _ : Unit => φ) z.val := by
  let L := S.maximal.connection_level s
  have hf := CoordinateDensity.covectorSq_frame ((S.riemannian s).toSmoothMetric.invertible z)
    (S.setting.leafFrame_orthonormal L z) (mvfderiv S₃ (fun z : S.Leaf s => φ z.val) z)
  rw [CoordinateDensity.covectorSq_real] at hf
  refine congrArg Real.sqrt (hf.trans ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique,S.leaf_differential h s z i,Real.norm_eq_abs,sq_abs]
  rfl

end Curvature.Strategy.Slab
