import Curvature.Atoms.Sheet.SameRange
import Curvature.ProductSlab.SliceNorms
import Curvature.Recovery.FramedProduct
import Curvature.Recovery.Order.Cut

/-!
# Slice norms in the product chart and their suprema

For `st:fd175-1:spatial-norms` and `st:fd175-1:A0-source`, the applications of
`st:fm175-1:slice-measurable`. Two parametrizations of a level of the clock differ by an isometry,
so the slice norm depends only on the level. In the global transported chart it is the norm of a
continuous family of metrics on `ℝ³`. Hence on a cut of positive length the essential supremum in
time of the slice norms of a continuous array bounds every slice norm, also at the caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Level Setting)
open Connection.Temporal (ProductChart)
open DivCurl (arrayNorm)
open Harmonic (X volumeMeasure)
open ProductSlab (metricNorm)
open SliceMeasurable (timeMeasure)

section Levels

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {N N' : Type*} [TopologicalSpace N] [ChartedSpace X N]
  [IsManifold 𝓘(ℝ,X) ∞ N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [TopologicalSpace N'] [ChartedSpace X N'] [IsManifold 𝓘(ℝ,X) ∞ N'] [SecondCountableTopology N']
  [MeasurableSpace N'] [BorelSpace N'] {s : ℝ} {j : N → M} {j' : N' → M}

/-- The norms on a level do not depend on its parametrization. -/
theorem level_norm (L : Level I 𝓘(ℝ,X) t s j) (L' : Level I 𝓘(ℝ,X) t s j') {W : Type*}
    [NormedAddCommGroup W] (f : M → W) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (j x)) p (volumeMeasure (C.spatial L)) =
      eLpNorm (fun x => f (j' x)) p (volumeMeasure (C.spatial L')) := by
  obtain ⟨e,he,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 3) ℝ) L.smooth L'.smooth
    L.embedding L'.embedding L.injective L'.injective (L.full.trans L'.full.symm) (C.spatial L)
    (C.spatial L')
  have h := (e.toHomeomorph.measurableEmbedding).eLpNorm_map_measure (g := fun x => f (j' x))
    (p := p) (μ := volumeMeasure (C.spatial L))
  refine Eq.trans ?_ (h.symm.trans
    (congrArg (fun μ : Measure N' => eLpNorm (fun x => f (j' x)) p μ) hm.map_eq))
  exact congrArg (fun u => eLpNorm u p (volumeMeasure (C.spatial L)))
    (funext fun x => congrArg f (congrFun he x).symm)

end Levels

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval}

section Compare

variable {P P' : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)]
  [∀ s, SecondCountableTopology (P s)] {j : ∀ s, P s → M}
  [∀ s, TopologicalSpace (P' s)] [∀ s, ChartedSpace X (P' s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P' s)] [∀ s, MeasurableSpace (P' s)] [∀ s, BorelSpace (P' s)]
  [∀ s, SecondCountableTopology (P' s)] {j' : ∀ s, P' s → M}

/-- The slice norms of a slab do not depend on the parametrization of the leaves. -/
theorem FramedSlab.slice_unique (h : FramedSlab C J P j) (h' : FramedSlab C J P' j')
    {κ : Type*} [Fintype κ] (U : M → κ → ℝ) (p : ℝ≥0∞) (s : J) :
    h.leaves.slice p U s = h'.leaves.slice p U s :=
  level_norm C (h.level s) (h'.level s) (fun q => arrayNorm (U q)) p

end Compare

variable {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)]
  [∀ s, SecondCountableTopology (P s)] {j : ∀ s, P s → M} (h : FramedSlab C J P j)
  (Q : ProductChart C (J.carrier ×ˢ univ)) (K : ClosedCut J) {κ : Type*} [Fintype κ]
  {U : M → κ → ℝ}

namespace FramedSlab

/-- The point with the coordinates `(s,x)` over a cut. -/
def cutPoint (z : Icc K.left K.right × X) : M :=
  Q.slice (s := z.1.val) (fun _ => ⟨K.subset z.1.property,mem_univ _⟩) z.2

omit [∀ s, TopologicalSpace (P s)] in
theorem cutPoint_continuous : Continuous (cutPoint Q K) := by
  refine Q.embedding.continuous_iff.mpr ?_
  have : Q.map ∘ cutPoint Q K = fun z => (z.1.val,z.2) := funext fun z => Q.map_slice _ z.2
  rw [this]
  fun_prop

theorem cut_riemannian (s : Icc K.left K.right) :
    IsRiemannian 𝓘(ℝ,X) (fun x : X => Q.h (s.val,x) : BilinearField 𝓘(ℝ,X) X) :=
  Q.leaf_riemannian (s := s.val) fun _ => ⟨K.subset s.property,mem_univ _⟩

/-- The slice norm over a cut in the product chart. -/
theorem slice_chart (U : M → κ → ℝ) (p : ℝ≥0∞) (s : K.interval) : (h.over K).slice p U s =
    metricNorm (cut_riemannian Q K) p (fun z => arrayNorm (U (cutPoint Q K z))) s := by
  have L := Q.slice_level (s := s.val) fun _ => ⟨K.subset s.property,mem_univ _⟩
  refine (level_norm C (h.level (K.interval.inclusion K.subset s)) L (fun q => arrayNorm (U q))
    p).trans ?_
  have he {b b' : BilinearField 𝓘(ℝ,X) X} (hb : IsRiemannian 𝓘(ℝ,X) b)
      (hb' : IsRiemannian 𝓘(ℝ,X) b') (e : b = b') (f : X → ℝ) :
      eLpNorm f p (volumeMeasure hb) = eLpNorm f p (volumeMeasure hb') := by
    subst e
    rfl
  exact he (C.spatial L) (cut_riemannian Q K s) (Q.slice_metric _) _

include Q in
/-- On a cut of positive length the essential supremum of the slice norms of a continuous array is
their supremum over all times, including the caps. -/
theorem mixed_top (hK : K.left < K.right) (hU : Continuous U) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (h.over K).mixed ⊤ p U = (h.over K).sup p U := by
  have hc : Continuous fun z : Icc K.left K.right × X => CoordinateDensity.form (d := 3)
      (fun x : X => Q.h (z.1.val,x)) z.2 := by
    refine (Bel.ChartSmooth.smoothOn Q.smooth_h).continuousOn.comp_continuous
      (f := fun z : Icc K.left K.right × X => ((z.1.val,z.2) : ℝ × X)) (by fun_prop)
      fun z => ⟨K.subset z.1.property,mem_univ _⟩
  have hv : Continuous fun z => arrayNorm (U (cutPoint Q K z)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hU.comp (cutPoint_continuous Q K))).pow 2)
  have hs := (ProductSlab.slice_norms (cut_riemannian Q K) hK hc hv hp).2.1
  have he : (h.over K).slice p U =
      metricNorm (cut_riemannian Q K) p fun z => arrayNorm (U (cutPoint Q K z)) :=
    funext fun s => h.slice_chart Q K U p s
  rw [Leaves.mixed,Leaves.sup,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  simp only [enorm_eq_self]
  rw [he]
  exact hs.symm

include Q in
/-- An essential bound in time of an intersection norm holds on every leaf of the cut. -/
theorem slice_le_top (hK : K.left < K.right) (hU : Continuous U) {ps : List ℝ≥0∞} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hm : p ∈ ps) (s : K.interval) :
    (h.over K).slice p U s ≤ (h.over K).mixedMeet U ⊤ ps :=
  ((h.over K).slice_le_sup p U s).trans
    ((h.mixed_top Q K hK hU hp).ge.trans ((h.over K).mixed_le_meet ⊤ hm))

end FramedSlab

end Curvature.Recovery
