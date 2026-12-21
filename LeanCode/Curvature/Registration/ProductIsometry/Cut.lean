import Curvature.Registration.ProductIsometry.Metric

/-!
# Isometry of two cuts with common normal labels

For `st:P0-match:causal:local` and `st:P0-match:causal:restart`,
work on any retained domain, including one starting after zero.
The two original developments need only share their label space.
The induced metrics and the products on the cuts are the original
ones under the inclusion, through both faces.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.TimeCut.Structure
open Harmonic (X)
open Temporal (Leaf Parametrization)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)
variable {E H M E' H' N L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [TopologicalSpace L] [ChartedSpace X L] [IsManifold S ∞ L]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [T2Space M] [T2Space N]
    {J J' K : Time.Domain} {g : BilinearField I M} {f : BilinearField I' N}
    {t : M → ℝ} {u : N → ℝ} {F : ℝ × L → M} {G : ℝ × L → N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' u s)] [∀ s : J', IsManifold S ∞ (Leaf J' u s)]
    (C : Structure I t K) (C' : Structure I' u K)
    (h : Temporal.Space I g J t) (k : Temporal.Space I' f J' u)
    (P : Parametrization I g J t F) (Q : Parametrization I' f J' u G)
    (hK : K.carrier ⊆ J.carrier) (hK' : K.carrier ⊆ J'.carrier)

include h k P Q in
theorem product_isometry (ht : SmoothScalar I t) (hu : SmoothScalar I' u)
    (hc : ∀ s ∈ J.carrier, Causal.Cauchy I g (Curvature.normal I g t) (I.boundary M) t s)
    (hc' : ∀ s ∈ J'.carrier, Causal.Cauchy I' f (Curvature.normal I' f u) (I'.boundary N) u s)
    (he : ∀ r ∈ K.carrier, P.metric r = Q.metric r ∧ ∀ x, P.rate x r = Q.rate x r) :
    letI := C.charts
    letI := C.manifold
    letI := C'.charts
    letI := C'.manifold
    ∃ ψ : Cut u K ≃ₘ^∞⟮R,R⟯ Cut t K,
      HasChartExtensions R R ψ ∧ HasChartExtensions R R ψ.symm ∧
      inducedField R R ψ (C.metric g) = C'.metric f ∧
      restricted t K ∘ ψ = restricted u K ∧
      ∀ (s : K) x, ψ (Q.restrict hK' (s.val,x)) = P.restrict hK (s.val,x) := by
  letI := C.charts
  letI := C.manifold
  letI := C'.charts
  letI := C'.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  letI := leafCharts (t := u) hK'
  letI := leafManifold (t := u) hK'
  let A := C.temporalSpace h hK
  let B := C'.temporalSpace k hK'
  let P' := C.parametrization h P hK
  let Q' := C'.parametrization k Q hK'
  obtain ⟨PA,YA⟩ := P'.smooth_representatives A (C.smooth_clock ht)
    (fun _ hs => C.cauchy h P hK hc hs)
  obtain ⟨PB,YB⟩ := Q'.smooth_representatives B (C'.smooth_clock hu)
    (fun _ hs => C'.cauchy k Q hK' hc' hs)
  have hf := P'.identify_extensions Q' PA YB
  have hb := Q'.identify_extensions P' PB YA
  have hψ := hf.smooth_of_continuous (P'.identify Q').continuous
  have hψ' := hb.smooth_of_continuous (Q'.identify P').continuous
  let ψ : Cut u K ≃ₘ^∞⟮R,R⟯ Cut t K := ⟨(P'.identify Q').toEquiv,hψ,hψ'⟩
  refine ⟨ψ,hf,hb,?_,P'.identify_clock Q',P'.identify_point Q'⟩
  apply P'.isometry_of_product A Q' hψ (P'.identify_point Q') B
  intro r hr
  let s : K := ⟨r,hr⟩
  exact ⟨(C.label_metric h P hK s).trans
      ((he r hr).1.trans (C'.label_metric k Q hK' s).symm),
    fun x => (C.label_lapse h P hK s x).trans
      (((he r hr).2 x).trans (C'.label_lapse k Q hK' s x).symm)⟩

end Curvature.TimeCut.Structure
