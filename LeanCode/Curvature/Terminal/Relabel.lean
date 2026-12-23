import Curvature.Geometry.IsometricPullbacks
import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.Harmonic.SmallCarrier.Basic
import Curvature.Introduction.Development.Atlas
import Curvature.Introduction.Development.AtlasCut
import Curvature.Introduction.Development.Setting

/-!
# Maximal data and developments with new labels

For `st:fm198-1:physical-data`. A diffeomorphism onto the label manifold of a maximal vacuum datum
gives a datum on the new labels. A development of the first datum, with its product and its initial
embedding composed with the diffeomorphism, is a development of the second one. The spacetime and
its leaves do not change, so smoothness and admissibility are the same.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Terminal.Relabel

open Harmonic (X)
open IsometricPullback (tangent pull)
open Temporal (Leaf Parametrization ambient)

universe u v

local notation "S₃" => 𝓘(ℝ,X)

section Constraints

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M]
    [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ M] [IsManifold 𝓘(ℝ,X) ∞ N]
    (e : M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ N)
    {g k : BilinearField 𝓘(ℝ,X) M} {h l : BilinearField 𝓘(ℝ,X) N}
    (hg : IsRiemannian 𝓘(ℝ,X) g) (hh : IsRiemannian 𝓘(ℝ,X) h)
    (he : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) e h = g) (hk : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) e l = k)

include he in
theorem inverseGram {ι : Type*} [Fintype ι] [DecidableEq ι] (p : M)
    (b : Basis ι ℝ (TangentSpace S₃ p)) :
    Initial.inverseGram hg b = Initial.inverseGram hh (b.map (tangent e p)) := by
  subst he
  rfl

include he hk

theorem trace (p : M) : Initial.trace hg k p = Initial.trace hh l (e p) := by
  letI := tangent_finite S₃ p
  let b := finBasis ℝ (TangentSpace S₃ p)
  rw [Initial.trace_components hg k b,Initial.trace_components hh l (b.map (tangent e p)),
    inverseGram e hg hh he p b]
  subst hk
  rfl

theorem divergence (hl : Atlas.SmoothEntries Initial.basis l) (p : M)
    (h₀ : Initial.divergence hh l (e p) = 0) : Initial.divergence hg k p = 0 := by
  letI := tangent_finite S₃ p
  let b := finBasis ℝ (TangentSpace S₃ p)
  refine b.ext fun i => ?_
  have h₁ := Initial.divergence_components hh l (b.map (tangent e p)) i
  rw [h₀] at h₁
  have h₂ : Tensor.covariantDerivative Initial.basis hg.toSmoothMetric (Tensor.ofFormField k) =
      pull e (Tensor.covariantDerivative Initial.basis hh.toSmoothMetric
        (Tensor.ofFormField l)) := by
    rw [IsometricPullback.form e hk]
    exact IsometricPullback.covariantDerivative e hg hh he Initial.basis
      ((Tensor.regularOn_ofFormField_iff _).mpr hl)
  rw [Initial.divergence_components hg k b i,inverseGram e hg hh he p b,h₂,
    IsometricPullback.components]
  exact h₁.symm

theorem constraints (hl : Atlas.SmoothEntries Initial.basis l) (hc : Initial.Constraints hh l) :
    Initial.Constraints hg k := fun p => by
  obtain ⟨h₁,h₂,h₃⟩ := hc (e p)
  refine ⟨(trace e hg hh he hk p).trans h₁,divergence e hg hh he hk hl p h₂,?_⟩
  have h₄ : hg.scalar p = hh.scalar (e p) := hg.toSmoothMetric.scalar_map hh.toSmoothMetric
    (e.contMDiff.mdifferentiable (by simp)) (chartExtensions_of_smooth e.contMDiff) rfl
    (fun z u v => by subst he; rfl) p
  rw [h₄,h₃,Initial.normSq,Initial.normSq,IsometricPullback.form e hk,
    IsometricPullback.tensorNorm e hg hh he]

end Constraints

section Datum

variable (D : MaximalData.{u}) {N : Type v} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold 𝓘(ℝ,X) ∞ N] (e : N ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ D.M)

theorem metric : IsRiemannian S₃ (inducedField S₃ S₃ e D.g) :=
  Harmonic.SmallCarrier.riemannian e D.metric

theorem complete : (metric D e).LengthComplete :=
  (IsometricPullback.complete_iff e (metric D e) D.metric rfl).mpr D.complete

theorem regular : Atlas.SmoothEntries Initial.basis (inducedField S₃ S₃ e D.k) := by
  refine (Tensor.regularOn_ofFormField_iff _).mp ?_
  rw [IsometricPullback.form e (h := D.k) rfl]
  exact (IsometricPullback.regular_iff e Initial.basis (U := univ)).mpr D.k_regular

/-- The datum on the labels `N`, with both forms pulled back by `e : N → Σ`. -/
abbrev datum : MaximalData.{v} where
  M := N
  hausdorff := e.toHomeomorph.isEmbedding.t2Space
  countable := e.toHomeomorph.isEmbedding.secondCountableTopology
  connected := e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  g := inducedField S₃ S₃ e D.g
  metric := metric D e
  complete := complete D e
  k := inducedField S₃ S₃ e D.k
  regular := regular D e
  symmetric p _ _ := D.symmetric (e p) _ _
  constraints := constraints e (metric D e) D.metric rfl rfl D.regular D.constraints

/-- The intrinsic sizes of all orders do not depend on the labels. -/
theorem size (m : ℕ) : (datum D e).P m = D.P m :=
  IsometricPullback.initial_size (datum D e) D e rfl rfl m

end Datum

section Developments

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {t : M → ℝ}

/-- A normal parametrization with new labels. -/
theorem parametrization {N N' : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [TopologicalSpace N'] [ChartedSpace X N'] [IsManifold 𝓘(ℝ,X) ∞ N]
    {J : Time.Domain} {F : ℝ × N → M} (P : Parametrization I g J t F)
    (e : N' ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ N) :
    Parametrization I g J t fun z : ℝ × N' => F (z.1,e z.2) where
  embedding := P.embedding.comp ((Homeomorph.refl J).prodCongr e.toHomeomorph).isEmbedding
  onto := P.onto.comp ((Homeomorph.refl J).prodCongr e.toHomeomorph).surjective
  level s hs x := P.level s hs (e x)
  smooth s hs := (P.smooth s hs).comp e.contMDiff
  immersion s hs x := by
    have h := mfderiv_comp (I := S₃) (I' := S₃) (I'' := I) x
      ((P.smooth s hs).mdifferentiable (by simp) (e x)) (e.contMDiff.mdifferentiable (by simp) x)
    change Function.Injective (mfderiv S₃ I (ambient F s ∘ e) x)
    rw [h]
    exact (P.immersion s hs (e x)).comp (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  regular χ hχ a := by
    let ζ : OpenPartialHomeomorph N N' := e.symm.toHomeomorph.toOpenPartialHomeomorph
    have hξ : ζ.trans χ ∈ maximalAtlas S₃ ∞ N := by
      refine (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨?_,?_⟩
      · exact (contMDiffOn_of_mem_maximalAtlas hχ).comp e.symm.contMDiff.contMDiffOn fun _ h => h.2
      · exact e.contMDiff.comp_contMDiffOn
          ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono fun _ h => h.1)
    have ht : (ζ.trans χ).target = χ.target := by
      ext y
      exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
    have h := P.regular (ζ.trans χ) hξ a
    rw [Temporal.region,ht] at h
    exact h
  velocity s hs x := P.velocity s hs (e x)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)
    {N : Type v} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    (e : N ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ D.M)

include d in
/-- The development of the datum on the labels `N` on the same spacetime. Its product is
`(s,y) ↦ F(s,e(y))` and its initial embedding is `ι ∘ e`. -/
theorem development : Development (datum D e) I J g t (fun y : N => ι (e y))
    (fun z : ℝ × N => F (z.1,e z.2)) where
  space := d.space
  vacuum := d.vacuum
  boundary := d.boundary
  cauchy := d.cauchy
  complete := d.complete
  maximal := d.maximal
  asymptotic := d.asymptotic
  product := parametrization d.product e
  initial y := d.initial (e y)
  initial_metric := by
    have h (s : J) := (parametrization d.product e).metric_pullback d.space s
    have h' := d.product.metric_pullback d.space ⟨0,J.zero⟩
    refine (h ⟨0,J.zero⟩).trans ?_
    have hc := IsometricPullback.induced_comp e.contMDiff
      (d.product.map_smooth d.space ⟨0,J.zero⟩)
      (inducedField S₃ I (Temporal.inclusion J.toDomain t ⟨0,J.zero⟩) g)
    rw [← h'] at hc
    exact hc.symm.trans (congrArg (inducedField S₃ S₃ e) d.initial_metric)
  initial_second := by
    have h := (parametrization d.product e).second_pullback d.space ⟨0,J.zero⟩
    have h' := d.product.second_pullback d.space ⟨0,J.zero⟩
    refine h.trans ?_
    have hc := IsometricPullback.induced_comp e.contMDiff
      (d.product.map_smooth d.space ⟨0,J.zero⟩) (d.space.spacelike ⟨0,J.zero⟩).k
    rw [← h'] at hc
    exact hc.symm.trans (congrArg (inducedField S₃ S₃ e) d.initial_second)

/-- The clock and the weighted atlases are those of the first development. -/
theorem smooth_iff : (development d e).Smooth ↔ d.Smooth := Iff.rfl

theorem admissible_iff : (development d e).Admissible ↔ d.Admissible := Iff.rfl

/-- The leaf maps of the new product are those of the first one after `e`. -/
theorem slice_val (s : J) (y : N) :
    (development d e).slice s y = d.slice s (e y) := rfl

end Developments

end Curvature.Terminal.Relabel
