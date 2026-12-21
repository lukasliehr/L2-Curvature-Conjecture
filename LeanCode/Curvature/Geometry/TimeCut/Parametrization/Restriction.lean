import Curvature.Geometry.TimeCut.Parametrization.Paths
import Curvature.Geometry.TimeCut.Metric

/-!
# Restriction and corestriction of the normal product

For `st:finite-P1:cauchy-restriction`, the total representative off the
cut uses a fixed member of the retained interval and the same spatial
label. The product map on the actual subtype uses the original time.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J K : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ, X)

namespace Temporal.Parametrization
open TimeCut (Cut)

variable (P : Parametrization I g J t F) (hK : K.carrier ⊆ J.carrier)

private def stay (K : Time.Domain) (s : ℝ) : K := by
  classical
  exact if hs : s ∈ K.carrier then ⟨s,hs⟩ else Classical.arbitrary _

def restrict (z : ℝ × N) : Cut t K :=
  ⟨F ((stay K z.1).val,z.2),show t (F ((stay K z.1).val,z.2)) ∈ K.carrier by
    rw [P.level _ (hK (stay K z.1).property)]
    exact (stay K z.1).property⟩

theorem restrict_val {s : ℝ} (hs : s ∈ K.carrier) (x : N) :
    (P.restrict hK (s,x)).val = F (s,x) := by
  simp only [restrict,stay,dif_pos hs]

theorem restrict_embedding :
    Topology.IsEmbedding (fun z : K × N => P.restrict hK (z.1,z.2)) := by
  let e : K → J := K.inclusion hK
  have he : Topology.IsEmbedding e :=
    Topology.IsEmbedding.of_comp (K.inclusion_continuous hK)
      continuous_subtype_val Topology.IsEmbedding.subtypeVal
  let f : K × N → Cut t K := fun z => P.restrict hK (z.1,z.2)
  have hc : Topology.IsEmbedding (Subtype.val ∘ f) := by
    have hh : Subtype.val ∘ f = (fun z : J × N => F (z.1,z.2)) ∘ Prod.map e id :=
      funext fun z => P.restrict_val hK z.1.property z.2
    rw [hh]
    exact P.embedding.comp (he.prodMap Topology.IsEmbedding.id)
  exact Topology.IsEmbedding.of_comp (continuous_induced_rng.mpr hc.continuous)
    continuous_subtype_val hc

theorem restrict_onto :
    Function.Surjective (fun z : K × N => P.restrict hK (z.1,z.2)) := by
  intro p
  obtain ⟨⟨s,x⟩,he⟩ := P.onto p.val
  change F (s.val,x) = p.val at he
  have hs : s.val ∈ K.carrier := by
    rw [← P.level _ s.property x,he]
    exact p.property
  exact ⟨(⟨s.val,hs⟩,x),Subtype.ext ((P.restrict_val hK hs x).trans he)⟩

theorem restrict_level (s : ℝ) (hs : s ∈ K.carrier) (x : N) :
    (t ∘ Subtype.val) (P.restrict hK (s,x)) = s := by
  rw [Function.comp_apply,P.restrict_val hK hs,P.level _ (hK hs)]

theorem restrict_ambient {s : ℝ} (hs : s ∈ K.carrier) :
    Subtype.val ∘ ambient (P.restrict hK) s = ambient F s :=
  funext (P.restrict_val hK hs)

end Temporal.Parametrization

namespace TimeCut.Structure
open Temporal

variable (C : Structure I t K)

/-- Smoothness in the cut follows by applying the forward extension of
a cut chart to the ambient expression. -/
theorem corestrictWithinAt {L B A : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace B] [TopologicalSpace A] [ChartedSpace B A]
    {U : ModelWithCorners ℝ L B} {n : ℕ∞ω} (hn : n ≤ ∞)
    {f : A → Cut t K} {W : Set A} {x : A}
    (hf : ContMDiffWithinAt U I n (Subtype.val ∘ f) W x) :
    letI := C.charts
    ContMDiffWithinAt U R n f W x := by
  letI := C.charts
  let p := f x
  obtain ⟨φ,V,hV,hp,hd,he⟩ := C.forward p p p.val (mem_extChartAt_source _) (mem_extChartAt_source _)
  have hc := hf.continuousWithinAt
  have ha := (contMDiffWithinAt_iff_target.mp hf).2
  rw [contMDiffWithinAt_iff_target]
  refine ⟨Topology.IsEmbedding.subtypeVal.continuousWithinAt_iff.mpr hc,?_⟩
  have hφ := ((hd.contDiffAt (hV.mem_nhds hp)).of_le hn).comp_contMDiffWithinAt
    (f := extChartAt I p.val ∘ Subtype.val ∘ f) ha
  apply hφ.congr_of_eventuallyEq
  · filter_upwards [hc.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) p.val),
      ha.continuousWithinAt.preimage_mem_nhdsWithin (hV.mem_nhds hp)] with y hy hv
    exact (he (f y) hy hv).2.symm
  exact (he p (mem_extChartAt_source _) hp).2.symm

variable (P : Parametrization I g J t F) (hK : K.carrier ⊆ J.carrier)

theorem slice_smooth {s : ℝ} (hs : s ∈ K.carrier) :
    letI := C.charts
    ContMDiff S R ∞ (ambient (P.restrict hK) s) := by
  letI := C.charts
  intro x
  apply C.corestrictWithinAt le_rfl
  rw [P.restrict_ambient hK hs]
  exact P.smooth s (hK hs) x

theorem slice_immersion {s : ℝ} (hs : s ∈ K.carrier) (x : N) :
    letI := C.charts
    Function.Injective (mfderiv S R (ambient (P.restrict hK) s) x) := by
  letI := C.charts
  intro v w hv
  apply P.immersion s (hK hs) x
  rw [← P.restrict_ambient hK hs,
    mfderiv_comp _ (C.smooth.mdifferentiable (by simp) _)
      ((C.slice_smooth P hK hs).mdifferentiable (by simp) _)]
  exact congrArg (mfderiv R I Subtype.val (ambient (P.restrict hK) s x)) hv

end TimeCut.Structure
end Curvature
