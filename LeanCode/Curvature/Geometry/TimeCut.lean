import Curvature.Geometry.TimeCut.Atlas
import Curvature.Geometry.TimeCut.Metric

/-!
# Smooth time restriction of a temporal spacetime

The first part of `st:finite-P1:cauchy-restriction`. Inward charts
give a smooth atlas on the full subtype with its original topology,
including faces introduced at interior times. The inclusion is smooth
with invertible full differential and the assigned boundary consists
precisely of the attained endpoints of the smaller interval.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}

local notation "R" => (𝓡∂ 4)

namespace Family
variable (P : Family I J t K)

theorem boundary (p : Cut t K) : letI := P.charts
    (R).IsBoundaryPoint p ↔ t p.val ∈ K.ends := by
  letI := P.charts
  rw [ModelWithCorners.IsBoundaryPoint,frontier_range_modelWithCornersEuclideanHalfSpace,
    mem_setOf_eq,P.coordinate p p (mem_extChartAt_source p),(P p).into_zero,(P p).flat.center,
    mul_zero,zero_add,eq_comm,(P p).boundary]

theorem inclusion_smooth : letI := P.charts
    ContMDiff R I ∞ (Subtype.val : Cut t K → M) := by
  letI := P.charts
  intro p
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  obtain ⟨f,U,F⟩ := P.extensions p p p.val (mem_extChartAt_source p) (mem_extChartAt_source p.val)
  have hc := (F.smooth.contDiffAt (F.isOpen.mem_nhds F.mem)).contMDiffAt
  apply (hc.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := R) p,
    (continuousAt_extChartAt (I := R) p).preimage_mem_nhds (F.isOpen.mem_nhds F.mem)] with z hz hU
  exact (F.agrees z hz hU).symm

theorem inclusion_injective (p : Cut t K) : letI := P.charts
    Function.Injective (mfderiv R I Subtype.val p) := by
  letI := P.charts
  letI := P.manifold
  let l := (P p).into ∘ (P p).flat.e
  have hd : MDifferentiableAt I 𝓘(ℝ,Model) l p.val :=
    ((P p).into_smooth.contMDiff.contMDiffAt.comp p.val
      ((P p).flat.smooth (P p).flat.mem)).mdifferentiableAt (by simp)
  have he : extChartAt R p =ᶠ[𝓝 p] l ∘ Subtype.val :=
    mem_of_superset (extChartAt_source_mem_nhds (I := R) p) fun z hz => P.coordinate p z hz
  have hc := he.mfderiv_eq (I := R) (I' := 𝓘(ℝ,Model))
  rw [mfderiv_comp p hd (P.inclusion_smooth.mdifferentiable (by simp) p)] at hc
  intro v w h
  apply (chartD_invertible R (mem_extChartAt_source p)).injective
  rw [chartD,hc]
  exact congrArg (mfderiv I 𝓘(ℝ,Model) l p.val) h

theorem inclusion_invertible [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (hd : finrank ℝ E = 4) (p : Cut t K) : letI := P.charts
    (mfderiv R I Subtype.val p).IsInvertible := by
  letI := P.charts
  letI := P.manifold
  letI := tangent_finite R p
  letI := tangent_finite I p.val
  letI : T2Space (TangentSpace R p) := inferInstanceAs (T2Space Model)
  letI : T2Space (TangentSpace I p.val) := inferInstanceAs (T2Space E)
  let L := mfderiv R I Subtype.val p
  have he : finrank ℝ (TangentSpace R p) = finrank ℝ (TangentSpace I p.val) := by
    rw [tangent_finrank,tangent_finrank,hd,finrank_euclideanSpace_fin]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) he).mp (P.inclusion_injective p)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨P.inclusion_injective p,hs⟩).toContinuousLinearEquiv,rfl⟩

end Family

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)] (h : Temporal.Space I g J t)
    (hK : K.carrier ⊆ J.carrier)

/-- The claimed structure on the literal restriction of the clock. -/
def restrict [IsManifold I 1 M] : Structure I t K :=
  let P : Family I J t K := fun p => Classical.choice (patch_nonempty h hK p)
  ⟨P.charts,P.manifold,P.transitions,P.extensions,P.forward,P.inclusion_smooth,
    P.inclusion_invertible h.slab.dimension,P.boundary⟩

include h hK in
theorem clock_range : range (t ∘ (Subtype.val : Cut t K → M)) = K.carrier := by
  ext s
  constructor
  · rintro ⟨p,rfl⟩
    exact p.property
  · intro hs
    have hm := hK hs
    rw [← h.onto] at hm
    obtain ⟨p,rfl⟩ := hm
    exact ⟨⟨p,hs⟩,rfl⟩

end Curvature.TimeCut
