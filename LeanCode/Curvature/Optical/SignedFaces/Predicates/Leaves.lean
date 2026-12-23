import Curvature.Optical.SignedPhase.Restrict
import Curvature.Optical.ShortNull.Corestrict

/-!
# Fixed phases over other parametrizations of the leaves

The conditions on fixed signed optical phase data concern the phase on the slab and the charts of
the time slices. If a second family of spatial manifolds parametrizes the same slices, then it
differs from the first one by diffeomorphisms, so the same phase is fixed data over it with the same
constant. This is used in `st:fd149-2:predicates` to pass from the slices of the coordinate product
to the leaves of the restricted slab.
-/

open Filter Set Module Manifold IsManifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedPhase

open Angular (Sphere)
open ShortNull (exists_reparam)

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P Q : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, TopologicalSpace (Q r)]
    [∀ r, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P r)]
    [∀ r, IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ (P r)]
    [∀ r, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Q r)]
    [∀ r, IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ (Q r)]
    {j : ∀ r, P r → M} {k : ∀ r, Q r → M} {o o' : DivCurl.TimeOrientation I g} {F : ℝ × N → M}
    {σ : ℝ} {u : M × Sphere → ℝ} {t₀ t₁ K : ℝ}

/-- The same phase over a second parametrization of the slices. -/
theorem releaf
    (h : FixedPhase (V := EuclideanSpace ℝ (Fin 3)) I g J t P j o F σ u t₀ t₁ K)
    (A : Dispersive.TimeSlab (V := EuclideanSpace ℝ (Fin 3)) I g J t Q k o') :
    FixedPhase (V := EuclideanSpace ℝ (Fin 3)) I g J t Q k o' F σ u t₀ t₁ K where
  slab := A
  lt := h.lt
  short := h.short
  interval := h.interval
  lapse_mem := h.lapse_mem
  product := h.product
  phase := h.phase
  charts r θ := by
    obtain ⟨φ,hφ⟩ := exists_reparam (A.smooth r) (A.embedding r) (A.immersion r) (h.slab.smooth r)
      (h.slab.embedding r) (h.slab.immersion r) ((A.levels r).trans (h.slab.levels r).symm)
    obtain ⟨e,he⟩ := h.charts r θ
    refine ⟨φ.trans e,funext fun q => ?_⟩
    have h₁ : e (φ q) = opticalMap j u r θ (φ q) := congrFun he (φ q)
    change e (φ q) = opticalMap k u r θ q
    rw [h₁]
    simp only [opticalMap,hφ]
  one_le := h.one_le
  null_lapse := h.null_lapse
  angular := h.angular
  gram := h.gram

end Curvature.Optical.FixedPhase
