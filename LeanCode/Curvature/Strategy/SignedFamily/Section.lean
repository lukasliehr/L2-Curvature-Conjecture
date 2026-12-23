import Curvature.Atoms.Sheet.CutMeasure
import Curvature.Atoms.WeakRegular.Initial
import Curvature.Dispersive.Phase.Slab

/-!
# Level surfaces in one time slice

For the sections `P_{t,v}` of `st:improve2:phases`. A smooth scalar whose slice gradient does not
vanish on a time slice has levels there which are empty or smooth embedded surfaces. They carry the
induced metric, the induced area and the half norm of the scalar gradient form. The construction
uses one slice only, so it includes both caps and the slice of a singleton strip.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Coarea

open NullSetting (Plane)
open TimeCut (Cut restricted leafCharts leafManifold)
open Temporal (Leaf inclusion)
open Harmonic (X)

local notation "S₃" => 𝓘(ℝ,X)
local notation "D₂" => 𝓘(ℝ,Plane)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t w : M → ℝ} {J K : Time.Domain}

/-- The level of a scalar in the slice at time r. -/
abbrev leafLevel (J : Time.Domain) (t w : M → ℝ) (r : J) (c : ℝ) : Set (Leaf J t r) :=
  {x | x ∈ (univ : Set (Leaf J t r)) ∧ w x.val = c}

/-- The inclusion of a level surface in the slab. -/
def leafInclusion (J : Time.Domain) (t w : M → ℝ) (r : J) (c : ℝ) : leafLevel J t w r c → M :=
  fun x => x.val.val

omit [TopologicalSpace M] in
theorem leafInclusion_range (r : J) (c : ℝ) :
    range (leafInclusion J t w r c) = {p | t p = r.val ∧ w p = c} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.property,x.property.2⟩
  · exact fun hp => ⟨⟨⟨p,hp.1⟩,mem_univ _,hp.2⟩,rfl⟩

theorem leafInclusion_embedding (r : J) (c : ℝ) :
    Topology.IsEmbedding (leafInclusion J t w r c) :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [ChartedSpace H M] [TopologicalSpace M]
  [TopologicalSpace H] in
/-- The area depends on the metric only. -/
theorem volume_congr {P : Type*} [TopologicalSpace P] [ChartedSpace Plane P]
    [IsManifold 𝓘(ℝ,Plane) ∞ P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {G G' : BilinearField D₂ P} (hg : IsRiemannian D₂ G) (hg' : IsRiemannian D₂ G')
    (he : G = G') : hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) =
      hg'.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) := by
  subst G'
  rfl

/-- Two immersed embeddings with the same range induce the same area. -/
theorem area_same_range [MeasurableSpace M] [BorelSpace M] {P Q : Type*}
    [TopologicalSpace P] [ChartedSpace Plane P] [IsManifold 𝓘(ℝ,Plane) ∞ P]
    [TopologicalSpace Q] [ChartedSpace Plane Q] [IsManifold 𝓘(ℝ,Plane) ∞ Q]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
    {i : P → M} {k : Q → M} (hi : ContMDiff D₂ I ∞ i) (hk : ContMDiff D₂ I ∞ k)
    (ei : Topology.IsEmbedding i) (ek : Topology.IsEmbedding k)
    (di : ∀ q, Function.Injective (mfderiv D₂ I i q))
    (dk : ∀ q, Function.Injective (mfderiv D₂ I k q)) (he : range i = range k)
    (hg : IsRiemannian D₂ (inducedField D₂ I i g)) (hh : IsRiemannian D₂ (inducedField D₂ I k g)) :
    (hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ)).map i =
      (hh.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ)).map k := by
  obtain ⟨e,hc,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 2) ℝ) hi hk ei ek di dk he
    hg hh
  exact (congrArg (fun f => Measure.map f (hg.toSmoothMetric.volumeMeasure
    (EuclideanSpace.basisFun (Fin 2) ℝ))) hc.symm).trans
      ((Measure.map_map ek.continuous.measurable e.continuous.measurable).symm.trans
        (congrArg (Measure.map k) hm.map_eq))

namespace TemporalSlab

variable (h : TemporalSlab (V := X) I g J t (Leaf J t) (inclusion J t)) (hw : SmoothScalar I w)
    {r : J} (hr : ∀ x : Leaf J t r, 0 < slope I g t w x.val)
include h hw hr

theorem leaf_surjective (x : Leaf J t r) :
    Function.Surjective (mvfderiv S₃ (w ∘ inclusion J t r) x) := by
  intro z
  let G := sliceGradient I g t w x.val
  have hG : 0 < g x.val G G := Real.sqrt_pos.mp (hr x)
  have ht : mvfderiv I t x.val G = 0 := Dispersive.sliceGradient_tangent h w x.val
  have hm : G ∈ LinearMap.ker (mvfderiv I t (inclusion J t r x)).toLinearMap := ht
  rw [← h.tangent_eq_ker r x] at hm
  obtain ⟨v,hv⟩ := hm
  have hd (y : TangentSpace S₃ x) : mvfderiv S₃ (w ∘ inclusion J t r) x y =
      mvfderiv I w x.val (mfderiv S₃ I (inclusion J t r) x y) :=
    mfderiv_comp_apply x (hw.mdifferentiable _) ((h.smooth r).mdifferentiable (by simp) x) y
  have hv' : mfderiv S₃ I (inclusion J t r) x v = G := hv
  refine ⟨((z : ℝ) / g x.val G G) • v,?_⟩
  rw [map_smul,hd,hv',← Dispersive.sliceGradient_pair h w ht]
  exact div_mul_cancel₀ (z : ℝ) hG.ne'

/-- A regular level in a slice is an embedded surface. -/
theorem leaf_embedded (c : ℝ) : IsEmbeddedSlice (V := X) ℝ Plane (leafLevel J t w r c) :=
  embedded_level (ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]))
    (by simp [Plane]) isOpen_univ
    ((scalar_contMDiff hw).comp (h.smooth r)).contMDiffOn (fun p _ => h.leaf_surjective hw hr p) c

/-- The inclusion of a level surface in the slab is a smooth immersion. -/
theorem leaf_immersed (c : ℝ) :
    letI := (h.leaf_embedded hw hr c).charted
    ContMDiff D₂ I ∞ (leafInclusion J t w r c) ∧
      ∀ x, mfderiv D₂ I (leafInclusion J t w r c) x = (mfderiv S₃ I (inclusion J t r) x.val).comp
        (mfderiv D₂ S₃ (Subtype.val : leafLevel J t w r c → Leaf J t r) x) := by
  letI := (h.leaf_embedded hw hr c).charted
  letI := (h.leaf_embedded hw hr c).manifold
  have hi := (h.leaf_embedded hw hr c).inclusion_smooth
  exact ⟨(h.smooth r).comp hi,fun x => mfderiv_comp x ((h.smooth r).mdifferentiable (by simp) x.val)
    (hi.mdifferentiable (by simp) x)⟩

/-- The induced metric of a level surface. -/
theorem leaf_metric (c : ℝ) :
    letI := (h.leaf_embedded hw hr c).charted
    IsRiemannian D₂ (inducedField D₂ I (leafInclusion J t w r c) g) := by
  letI := (h.leaf_embedded hw hr c).charted
  have he : inducedField D₂ I (leafInclusion J t w r c) g =
      inducedField D₂ S₃ (Subtype.val : leafLevel J t w r c → Leaf J t r)
        (inducedField S₃ I (inclusion J t r) g) := by
    funext x
    ext v u
    rw [inducedField_apply,(h.leaf_immersed hw hr c).2]
    rfl
  rw [he]
  exact (h.leaf_embedded hw hr c).smooth_metric_of_positive (h.slice_metric r)

theorem leaf_injective (c : ℝ) :
    letI := (h.leaf_embedded hw hr c).charted
    ∀ x, Function.Injective (mfderiv D₂ I (leafInclusion J t w r c) x) := by
  letI := (h.leaf_embedded hw hr c).charted
  letI := (h.leaf_embedded hw hr c).manifold
  intro x
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  by_contra hn
  have hp := (h.leaf_metric hw hr c).positive x v hn
  rw [inducedField_apply,hv,map_zero] at hp
  exact lt_irrefl _ hp

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The induced area of a level surface, as a measure on the slab. -/
def leafArea (c : ℝ) : Measure M :=
  letI := (h.leaf_embedded hw hr c).charted
  letI := (h.leaf_embedded hw hr c).manifold
  ((h.leaf_metric hw hr c).toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ)).map
    (leafInclusion J t w r c)

/-- The half norm of the scalar gradient form on a level surface. The value is the norm of the
unique element of the half space with the given representative. -/
def leafTrace [T2Space M] (c : ℝ) (f : leafLevel J t w r c → ℝ) (a : ℝ) : Prop :=
  letI := (h.leaf_embedded hw hr c).charted
  letI := (h.leaf_embedded hw hr c).manifold
  Atoms.Scalar.Trace (h.leaf_metric hw hr c) f a

end TemporalSlab
end Curvature.Coarea
