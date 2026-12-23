import Curvature.Cartan.Slab
import Curvature.Geometry.IsometricPullbacks.Distance
import Curvature.Geometry.NormalLapse.Relabel
import Curvature.Recovery.Datum.Product

/-!
# A framed product as a reference slab

The first clause of field (a) in `st:fd179-1:low`. The spatial coordinate is a global chart of each
level of the clock. With these charts the framed product over `[a,b]` with the labels of its first
level is a reference slab of `st:cartan-wave:slab`. Its lapse lies in `[1/2,1]` by definition.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.FramedProduct

open Connection (Setting)
open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {a b Λ : ℝ} (P : FramedProduct C a b Λ)

/-- The spatial coordinate of a level of the clock. -/
def levelHomeo (s : P.domain) : Leaf P.domain t s ≃ₜ X where
  toFun q := (P.chart.map q.val).2
  invFun x := ⟨P.leaf s x,(P.slab.level s).full.subset (mem_range_self x)⟩
  left_inv q := Subtype.ext (P.chart.embedding.injective
    ((P.chart.map_slice (fun x => ⟨s.property,mem_univ x⟩) _).trans
      (Prod.ext (((P.chart.clock q.val).trans q.property).symm) rfl)))
  right_inv x := congrArg Prod.snd (P.chart.map_slice (fun x => ⟨s.property,mem_univ x⟩) x)
  continuous_toFun := continuous_snd.comp
    (P.chart.embedding.continuous.comp continuous_subtype_val)
  continuous_invFun := (P.slab.level s).embedding.continuous.subtype_mk _

/-- The global chart of a level given by its spatial coordinate. -/
@[implicit_reducible] def levelCharts (s : P.domain) : ChartedSpace X (Leaf P.domain t s) :=
  (P.levelHomeo s).toOpenPartialHomeomorph.singletonChartedSpace rfl

attribute [local instance] levelCharts

theorem levelManifold (s : P.domain) : IsManifold S ∞ (Leaf P.domain t s) :=
  (P.levelHomeo s).toOpenPartialHomeomorph.isManifold_singleton rfl

attribute [local instance] levelManifold

/-- The spatial coordinate as a diffeomorphism. -/
def levelDiffeo (s : P.domain) : Leaf P.domain t s ≃ₘ^∞⟮S,S⟯ X where
  toEquiv := (P.levelHomeo s).toEquiv
  contMDiff_toFun q := contMDiffAt_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := S) (n := ∞) q) (mem_chart_source X q)
  contMDiff_invFun x := (contMDiffOn_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := S) (n := ∞) ((P.levelHomeo s).symm x))).contMDiffAt univ_mem

theorem inclusion_level (s : P.domain) :
    inclusion P.domain t s = P.leaf s ∘ P.levelDiffeo s :=
  funext fun q => congrArg Subtype.val ((P.levelHomeo s).symm_apply_apply q).symm

/-- The first level of the product. -/
def first : P.domain := ⟨a,left_mem_Icc.mpr P.lt.le⟩

/-- The reference slab of a framed product, with the levels of the clock as leaves. -/
theorem reference : Cartan.ReferenceSlab C P.domain P.first b
    fun z => P.point (z.1,P.levelDiffeo P.first z.2) := by
  let Q (s : P.domain) := P.normalProduct.relabel (P.levelDiffeo s)
  have he (s : P.domain) : inclusion P.domain t s =
      NormalLapse.leaf (fun z : ℝ × Leaf P.domain t s => P.point (z.1,P.levelDiffeo s z.2))
        s.val := (P.inclusion_level s).trans (funext fun q => (P.point_leaf s _).symm)
  have hr (s : P.domain) : IsRiemannian S (inducedField S I (inclusion P.domain t s) g) := by
    rw [he s]
    exact (Q s).slice_metric s.property
  have hl (s : P.domain) := Cartan.ReferenceSlab.level_of_embedding s
    (he s ▸ (Q s).leaf_smooth s.property) (hr s)
  have hf (s : P.domain) : inducedField S S (P.levelDiffeo s) (inducedField S I (P.leaf s) g) =
      inducedField S I (inclusion P.domain t s) g := by
    rw [P.inclusion_level s]
    funext q
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    have hd := mfderiv_comp q ((P.slab.level s).smooth.mdifferentiable (by simp) _)
      ((P.levelDiffeo s).contMDiff.mdifferentiable (by simp) q)
    simp only [inducedField_apply]
    rw [hd]
    rfl
  exact ⟨rfl,P.width,Q P.first,P.slab.vacuum,fun p => (P.lapse_range p).2,hl,fun s =>
    (IsometricPullback.complete_iff (P.levelDiffeo s) _ (C.spatial (P.slab.level s))
      (hf s)).mpr (P.slab.complete s),P.slab.coulomb⟩

end Curvature.Recovery.FramedProduct
