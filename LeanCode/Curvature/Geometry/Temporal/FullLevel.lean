import Curvature.Geometry.Temporal.Second
import Curvature.Geometry.EmbeddedClock

/-!
# Full clock fibres and their tangent inclusions

The spatial coordinate of a flattening chart is used as the leaf
chart, including on an attained time face. The inclusion differential
is computed on the full three-dimensional tangent space.

See `st:fd010-1:normal-data`, `st:xt-001:full-leaf`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

namespace Space
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

include h

omit [IsManifold I ∞ M] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem tangent_chart (s : J) (p : Leaf J t s) :
    ∃ (c : FlatChart I J t p.val) (χ : OpenPartialHomeomorph (Leaf J t s) X)
      (hχ : χ ∈ maximalAtlas S ∞ (Leaf J t s)) (hp : p ∈ χ.source),
      (c.e ∘ inclusion J t s =ᶠ[𝓝 p] fun q => (0,χ q)) ∧
      ∀ v, mfderiv I 𝓘(ℝ,Model) c.e p.val (mfderiv S I (inclusion J t s) p v) =
        (0,Atlas.differential hχ hp v) := by
  obtain ⟨c,χ,hχ,hp,he⟩ := h.inclusion_chart s p
  let L : X →L[ℝ] Model := ContinuousLinearMap.inr ℝ ℝ X
  have he' : c.e ∘ inclusion J t s =ᶠ[𝓝 p] L ∘ χ := he
  have hd := he'.mfderiv_eq (I := S) (I' := 𝓘(ℝ,Model))
  have hl := L.differentiableAt (x := χ p) |>.mdifferentiableAt
  have hx := (contMDiffAt_of_mem_maximalAtlas hχ hp).mdifferentiableAt (by simp)
  have hc := (c.smooth c.mem).mdifferentiableAt (by simp)
  erw [mfderiv_comp (f := inclusion J t s) p hc ((h.slab.smooth s).mdifferentiable (by simp) p),
    mfderiv_comp p hl hx, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv] at hd
  exact ⟨c,χ,hχ,hp,he,fun v => DFunLike.congr_fun hd v⟩

theorem transverse (s : J) (p : Leaf J t s) :
    ∃ c : FlatChart I J t p.val,
      ∀ v, (mfderiv I 𝓘(ℝ,Model) c.e p.val v).1 = 0 ↔ mvfderiv I t p.val v = 0 := by
  obtain ⟨c,χ,hχ,hp,_,hd⟩ := h.tangent_chart s p
  refine ⟨c, fun v => ⟨fun hv => ?_,fun hv => ?_⟩⟩
  · let L := mfderiv I 𝓘(ℝ,Model) c.e p.val
    let u := (Atlas.differential hχ hp).symm (L v).2
    have hu : v = mfderiv S I (inclusion J t s) p u := by
      apply (c.invertible h.slab.dimension c.mem).injective
      rw [hd]
      exact Prod.ext hv (ContinuousLinearEquiv.apply_symm_apply _ _).symm
    rw [hu]
    exact h.slab.dt_slice s p u
  · have hm : v ∈ LinearMap.range (mfderiv S I (inclusion J t s) p).toLinearMap := by
      rw [h.slab.tangent_eq_ker]
      exact hv
    obtain ⟨u,rfl⟩ := hm
    exact congrArg Prod.fst (hd u)

omit [IsManifold I ∞ M] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem normal_pair (p : M) :
    g p (-gradient I g t p) (normal I g t p) = -(lapse I g t p)⁻¹ := by
  have hl := h.slab.lapse_pos p
  have he : -gradient I g t p = (lapse I g t p)⁻¹ • normal I g t p := by
    rw [normal,neg_smul,smul_neg,inv_smul_smul₀ hl.ne']
  rw [he,map_smul (g p),smul_apply,smul_eq_mul,h.slab.unit,mul_neg_one]

end Space
end Curvature.Temporal
