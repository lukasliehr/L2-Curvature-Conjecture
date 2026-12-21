import Curvature.Registration.Physical.Basic

/-!
# Smooth slabs use the same normal labels

For `st:registration:slab`, a smooth clock and the Cauchy property make
the given parametrization a smooth diffeomorphism. Use the normal product
theorem with one spatial diffeomorphism as data and uniqueness along
the normal lines. All chart germs restrict to the closed interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)

namespace Physical

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)


theorem smooth_of_clock (ht : SmoothScalar I t) : h.Smooth := by
  obtain ⟨r,hr,_⟩ := J.proper
  let s : J := ⟨r,hr⟩
  let d := h.slice s
  let G := h.space.labelled ht h.cauchy d
  have H := h.space.labelled_product ht h.cauchy d
  have P : Temporal.Parametrization I g J t G := H.1
  have hp : NormalLapse.Product (V := X) I g J t G := H.2.1
  have he : EqOn F G (J.carrier ×ˢ univ) := H.2.2.2.2 F h.param (fun _ => rfl)
  have he' (u : ℝ) (hu : u ∈ J.carrier) (z : N) : F (u,z) = G (u,z) :=
    he (show (u,z) ∈ J.carrier ×ˢ (univ : Set N) from ⟨hu,mem_univ _⟩)
  have hlabel : h.param.label = P.label := by
    funext p
    obtain ⟨⟨u,z⟩,rfl⟩ := h.param.homeo.surjective p
    change h.param.label (F (u.val,z)) = P.label (F (u.val,z))
    refine (h.param.label_map u z).trans ?_
    rw [he' _ u.property]
    exact (P.label_map u z).symm
  refine ⟨⟨hp.dimension,hp.spatial,hp.metric,hp.atlas,ht,hp.timelike,
    h.param.embedding,h.param.onto,h.param.level,?_,h.param.velocity⟩,?_⟩
  · intro χ hχ u hu z hz p ha
    rw [he' _ hu] at ha
    obtain ⟨R,hR⟩ := hp.chart χ hχ u hu z hz p ha
    exact ⟨⟨R.D,R.f,R.isOpen,R.smooth,
      fun v hv x hx hV => by rw [he' _ hv]; exact R.maps v hv x hx hV,
      fun v hv x hx hV => by rw [he' _ hv]; exact R.agrees v hv x hx hV,
      R.invertible⟩,hR⟩
  · rw [hlabel]
    exact (H.2.2.2.1 P).1

theorem smooth_iff : h.Smooth ↔ SmoothScalar I t :=
  ⟨fun hs => hs.1.clock,h.smooth_of_clock⟩

end Physical
end Curvature.Registration
