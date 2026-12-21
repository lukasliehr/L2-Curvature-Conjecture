import Curvature.Geometry.TimeCut.Leaf
import Curvature.Geometry.TimeCut.Parametrization
import Curvature.Geometry.TimeCut.Cauchy

/-!
# Cauchy leaves on a time restriction

The cut, boundary equality, metric, full leaves, parametrization and
Cauchy assertion of `st:finite-P1:cauchy-restriction` use a single
choice of smooth atlas on the subtype. K is an arbitrary smaller time
domain. Neither domain is required to contain zero.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {g : BilinearField I M} {J K : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Temporal.Leaf J t s)]

local notation "R" => (𝓡∂ 4)

theorem cauchy_restriction (h : Temporal.Space I g J t)
    (P : Temporal.Parametrization I g J t F)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)
    (hK : K.carrier ⊆ J.carrier) :
    let C := restrict h hK
    letI := C.charts
    letI := leafCharts (t := t) hK
    IsManifold R ∞ (Cut t K) ∧ IsLorentzian R (C.metric g) ∧
      (R).boundary (Cut t K) = ⋃ s ∈ K.ends, restricted t K ⁻¹' {s} ∧
      (∀ s : K, IsManifold 𝓘(ℝ,X) ∞ (Temporal.Leaf K (restricted t K) s)) ∧
      Temporal.Space R (C.metric g) K (restricted t K) ∧
      Temporal.Parametrization R (C.metric g) K (restricted t K) (P.restrict hK) ∧
      ∀ s ∈ K.carrier, Causal.Cauchy R (C.metric g) (normal R (C.metric g) (restricted t K))
        ((R).boundary (Cut t K)) (restricted t K) s := by
  let C := restrict h hK
  letI := C.charts
  letI := leafCharts (t := t) hK
  have H := C.temporalSpace h hK
  exact ⟨C.manifold,C.lorentzian h.slab.metric,H.boundary_eq,leafManifold hK,H,
    C.parametrization h P hK,fun _ hs => C.cauchy h P hK hall hs⟩

end Curvature.TimeCut
