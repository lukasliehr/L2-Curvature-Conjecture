import Curvature.Introduction.Development.Restriction
import Curvature.Geometry.NormalProduct

/-!
# Smoothness and isomorphisms of labelled maximal developments

Definition 137.3 and Lemma 137.8. Smoothness is smoothness of the
clock. The product already in the development is then a smooth normal
product with a smooth inverse, including on the time faces.

See `st:main:development`, `st:main:normal-product`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf Space Parametrization ambient)

local notation "S" => 𝓘(ℝ,X)

namespace Development

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem trajectory_eq (hd : d.Smooth) :
    EqOn F (fun z => d.space.trajectory hd d.cauchy (ι z.2) z.1) (J.carrier ×ˢ univ) := by
  obtain ⟨hc,he,hi,hr⟩ := d.initial_embedding
  have H := d.space.normal_product hd d.cauchy ⟨0,J.zero⟩ hc he hi hr
  exact H.2.2.2.2 F d.product d.initial

theorem smooth_product (hd : d.Smooth) :
    Temporal.ProductConclusion I g J.toDomain t ⟨0,J.zero⟩ ι F := by
  obtain ⟨hc,he,hi,hr⟩ := d.initial_embedding
  let G := fun z : ℝ × D.M => d.space.trajectory hd d.cauchy (ι z.2) z.1
  obtain ⟨P,Q,_,hs,hu⟩ := d.space.normal_product hd d.cauchy ⟨0,J.zero⟩ hc he hi hr
  have heq : EqOn F G (J.carrier ×ˢ univ) := d.trajectory_eq hd
  refine ⟨d.product,?_,d.initial,?_,fun L hL h₀ => (hu L hL h₀).trans heq.symm⟩
  · refine ⟨Q.dimension,Q.spatial,Q.metric,Q.atlas,Q.clock,Q.timelike,d.product.embedding,
      d.product.onto,d.product.level,?_,d.product.velocity⟩
    intro χ hχ s hs x hx a ha
    obtain ⟨R,hR⟩ := Q.chart χ hχ s hs x hx a (by
      change G (s,x) ∈ _
      rw [← heq (show (s,x) ∈ J.carrier ×ˢ univ from ⟨hs,trivial⟩)]
      exact ha)
    refine ⟨⟨R.D,R.f,R.isOpen,R.smooth,?_,?_,R.invertible⟩,hR⟩
    · intro r hr y hy hu
      rw [heq (show (r,y) ∈ J.carrier ×ˢ univ from ⟨hr,trivial⟩)]
      exact R.maps r hr y hy hu
    · intro r hr y hy hu
      rw [heq (show (r,y) ∈ J.carrier ×ˢ univ from ⟨hr,trivial⟩)]
      exact R.agrees r hr y hy hu
  · intro R
    have H : R.homeo = P.homeo := by
      ext z
      exact heq (show (z.1.val,z.2) ∈ J.carrier ×ˢ univ from ⟨z.1.property,trivial⟩)
    have hL : R.label = P.label := by unfold Parametrization.label; rw [H]
    rw [hL]
    exact hs P

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {g' : BilinearField I' M'} {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t' s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t' s)]

/-- The two developments use the same labelled datum and clock
interval. At a face both directions have smooth open representatives. -/
structure Isomorphism (_d : Development D I J g t ι F) (_d' : Development D I' J g' t' ι' F') where
  map : M ≃ₘ^∞⟮I,I'⟯ M'
  forward : HasChartExtensions I I' map
  inverse : HasChartExtensions I' I map.symm
  metric : ∀ p u v, g' (map p) (mfderiv I I' map p u) (mfderiv I I' map p v) = g p u v
  clock : t' ∘ map = t
  labelled : map ∘ ι = ι'

end Development
end Curvature
