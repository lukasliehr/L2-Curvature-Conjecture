import Curvature.Geometry.Temporal.Basic
import Curvature.Geometry.ParameterRegularity

/-!
# Normal parametrizations and the inverse label map

Definitions 137.2(3), 10.47 and 137.3. The total map on real parameters
is constrained only on the indicated interval. It is the homeomorphism
on the subtype that has the inverse, and only its fixed-time maps are
assumed spatially smooth.

See `st:classical-assembly:setting`, `st:fd010-1:normal-data`, `st:fd010-1:normal-regularity`, `st:geometry:normal-parametrization-identities`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]

local notation "S" => 𝓘(ℝ, X)

def ambient (F : ℝ × N → M) (s : ℝ) (x : N) := F (s,x)

def inLabels (F : ℝ × N → M) (χ : OpenPartialHomeomorph N X) (z : Model) :=
  F (z.1,χ.symm z.2)

def region (I : ModelWithCorners ℝ E H) (J : Time.Domain) (F : ℝ × N → M)
    (χ : OpenPartialHomeomorph N X) (a : M) : Set Model :=
  (J.carrier ×ˢ χ.target) ∩ inLabels F χ ⁻¹' (extChartAt I a).source

structure Parametrization (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (J : Time.Domain) (t : M → ℝ) (F : ℝ × N → M) : Prop where
  embedding : Topology.IsEmbedding (fun z : J × N => F (z.1,z.2))
  onto : Function.Surjective (fun z : J × N => F (z.1,z.2))
  level : ∀ s ∈ J.carrier, ∀ x, t (F (s,x)) = s
  smooth : ∀ s ∈ J.carrier, ContMDiff S I ∞ (ambient F s)
  immersion : ∀ s ∈ J.carrier, ∀ x, Function.Injective (mfderiv S I (ambient F s) x)
  regular : ∀ χ ∈ maximalAtlas S ∞ N, ∀ a,
    Parameter.OnBoxes (region I J F χ a) (extChartAt I a ∘ inLabels F χ)
  velocity : ∀ s ∈ J.carrier, ∀ x a, F (s,x) ∈ (extChartAt I a).source →
    HasDerivWithinAt (fun r => extChartAt I a (F (r,x)))
      (chartD I a (F (s,x)) (normalVelocity I g t (F (s,x)))) J.carrier s

namespace Parametrization
variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} (P : Parametrization I g J t F)

def homeo : J × N ≃ₜ M := P.embedding.toHomeomorphOfSurjective P.onto

def label (p : M) : N := (P.homeo.symm p).2

def map (s : J) (x : N) : Leaf J t s := ⟨F (s.val,x),P.level _ s.property x⟩

theorem inclusion_map (s : J) : inclusion J t s ∘ P.map s = ambient F s.val := rfl

theorem fst_inverse (p : M) : (P.homeo.symm p).1.val = t p := by
  obtain ⟨z,rfl⟩ := P.homeo.surjective p
  rw [P.homeo.symm_apply_apply]
  exact (P.level _ z.1.property z.2).symm

theorem inverse_level (s : J) (p : Leaf J t s) :
    P.homeo.symm p.val = (s,P.label p.val) :=
  Prod.ext (Subtype.ext ((P.fst_inverse p.val).trans p.property)) rfl

theorem label_map (s : J) (x : N) : P.label (P.map s x).val = x :=
  congrArg Prod.snd (P.homeo.symm_apply_apply (s,x))

theorem map_label (s : J) (p : Leaf J t s) : P.map s (P.label p.val) = p := by
  apply Subtype.ext
  change P.homeo (s,P.label p.val) = p.val
  rw [← P.inverse_level s p,P.homeo.apply_symm_apply]

theorem bijective (s : J) : Function.Bijective (P.map s) :=
  ⟨Function.LeftInverse.injective (g := P.label ∘ inclusion J t s) (P.label_map s),
    fun p => ⟨_,P.map_label s p⟩⟩

include P in
theorem leaf_embedding (s : J) : Topology.IsEmbedding (ambient F s.val) :=
  P.embedding.comp (Topology.IsEmbedding.of_comp
    ((continuous_const (y := s)).prodMk continuous_id) continuous_snd Topology.IsEmbedding.id)

variable [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    (h : Space I g J t)
include h

theorem map_smooth (s : J) : ContMDiff S S ∞ (P.map s) :=
  h.corestrict (P.smooth s.val s.property)

theorem tangent (s : J) (x : N) :
    mfderiv S I (ambient F s.val) x =
      (mfderiv S I (inclusion J t s) (P.map s x)).comp (mfderiv S S (P.map s) x) :=
  mfderiv_comp _ ((h.slab.smooth s).mdifferentiable (by simp) _)
    ((P.map_smooth h s).mdifferentiable (by simp) x)

variable [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem derivative_bijective (s : J) (x : N) :
    Function.Bijective (mfderiv S S (P.map s) x) := by
  let L := mfderiv S S (P.map s) x
  have hi : Function.Injective L := by
    intro u v huv
    apply P.immersion s.val s.property x
    rw [P.tangent h s x]
    exact congrArg (mfderiv S I (inclusion J t s) (P.map s x)) huv
  letI := tangent_finite S x
  letI := tangent_finite S (P.map s x)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by rw [tangent_finrank,tangent_finrank])).mp hi⟩

def diffeo (h : Space I g J t) (s : J) : N ≃ₘ^∞⟮S,S⟯ Leaf J t s :=
  IsLocalDiffeomorph.diffeomorphOfBijective
    (fun x => chart_inverse (by simp) (P.map_smooth h s) (P.derivative_bijective h s x))
    (P.bijective s)

theorem diffeo_apply (s : J) (x : N) : P.diffeo h s x = P.map s x := rfl

theorem diffeo_symm_apply (s : J) (p : Leaf J t s) :
    (P.diffeo h s).symm p = P.label p.val := by
  apply (P.diffeo h s).injective
  exact ((P.diffeo h s).apply_symm_apply p).trans (P.map_label s p).symm

end Parametrization
end Curvature.Temporal
