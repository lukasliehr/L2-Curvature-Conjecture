import Curvature.Introduction.Development.ClockStrip
import Curvature.Geometry.Temporal.ProperTime

/-!
# Changing normal products through the time faces

For `st:P0-match:causal:local` and `st:zp-s030:strip`, a product
and the inverse of another product with the same labels and interval
compose in real time. At each cap use open representatives of both
maps. The two ambient models and carrier universes are independent.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf Parametrization SmoothInverse)

local notation "S" => 𝓘(ℝ,X)
variable {E H M E' H' N L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}

theorem HasChartExtensions.smooth_of_continuous [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {f : M → N} (he : HasChartExtensions I I' f) (hc : Continuous f) :
    ContMDiff I I' ∞ f := by
  intro p
  refine (contMDiffAt_iff_target_of_mem_source (mem_chart_source H' (f p))).mpr
    ⟨hc.continuousAt,?_⟩
  obtain ⟨φ,U,D⟩ := he p p (f p) (mem_extChartAt_source _) (mem_extChartAt_source _)
  have hh := D.isOpen.mem_nhds D.mem
  apply (((D.smooth.contDiffAt hh).contMDiffAt).comp p
    (contMDiffAt_extChartAt (I := I) (x := p))).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds hh] with q hq hu
  exact (D.agrees q hq hu).symm

namespace Temporal.Parametrization

variable [TopologicalSpace L] [ChartedSpace X L] {J : Time.Domain}
    {g : BilinearField I M} {f : BilinearField I' N} {t : M → ℝ} {u : N → ℝ}
    {F : ℝ × L → M} {G : ℝ × L → N}
    (P : Parametrization I g J t F) (Q : Parametrization I' f J u G)

/-- From Q to P in common real time and the same labels. -/
def identify : N ≃ₜ M := Q.homeo.symm.trans P.homeo

theorem identify_apply (p : N) : P.identify Q p = F (u p,Q.label p) := by
  change F ((Q.homeo.symm p).1.val,Q.label p) = _
  rw [Q.fst_inverse]

theorem identify_point (s : J) (x : L) : P.identify Q (G (s.val,x)) = F (s.val,x) :=
  congrArg P.homeo (Q.homeo.symm_apply_apply (s,x))

theorem identify_clock : t ∘ P.identify Q = u := by
  funext p
  rw [Function.comp_apply,P.identify_apply]
  have hu : u p ∈ J.carrier := (Q.fst_inverse p) ▸ (Q.homeo.symm p).1.property
  exact P.level _ hu _

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ L]

omit [IsManifold I ∞ M] in
theorem identify_extensions (hP : NormalLapse.Product (V := X) I g J t F)
    (hQ : SmoothInverse I' u Q.label) :
    HasChartExtensions I' I (P.identify Q) := by
  intro p a b ha hb
  let χ := chartAt X (Q.label p)
  have hχ : χ ∈ maximalAtlas S ∞ L := chart_mem_maximalAtlas (Q.label p)
  have hx : Q.label p ∈ χ.source := mem_chart_source _ _
  have hu (q : N) : u q ∈ J.carrier := (Q.fst_inverse q) ▸ (Q.homeo.symm q).1.property
  obtain ⟨φ,U,ho,hm,hφ,he⟩ := hQ χ hχ p hx a ha
  rw [P.identify_apply] at hb
  obtain ⟨R,hr⟩ := hP.chart χ hχ _ (hu p) _ hx b hb
  refine ⟨R.f ∘ φ,U ∩ φ ⁻¹' R.D,hφ.continuousOn.isOpen_inter_preimage ho R.isOpen,
    ⟨hm,?_⟩,R.smooth.comp (hφ.mono inter_subset_left) inter_subset_right,?_,?_⟩
  · rw [mem_preimage,(he p ha hm).2]
    exact hr
  · intro q hq hU
    obtain ⟨hz,hv⟩ := he q hq hU.1
    rw [P.identify_apply]
    exact R.maps _ (hu q) _ hz (hv ▸ hU.2)
  · intro q hq hU
    obtain ⟨hz,hv⟩ := he q hq hU.1
    rw [Function.comp_apply,hv,P.identify_apply]
    exact R.agrees _ (hu q) _ hz (hv ▸ hU.2)

variable [T2Space M] [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t) (ht : SmoothScalar I t)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)

include h ht hall in
theorem smooth_representatives :
    NormalLapse.Product (V := X) I g J t F ∧ SmoothInverse I t P.label := by
  obtain ⟨s,hs,_⟩ := J.proper
  let r : J := ⟨s,hs⟩
  let d := P.diffeo h r
  let W := h.labelled ht hall d
  obtain ⟨R,B,_,hi,hu⟩ := h.labelled_product ht hall d
  have he : EqOn F W (J.carrier ×ˢ univ) := hu F P (fun _ => rfl)
  have he' (v) (hv : v ∈ J.carrier) (x : L) : F (v,x) = W (v,x) :=
    he (show (v,x) ∈ J.carrier ×ˢ univ from ⟨hv,trivial⟩)
  constructor
  · refine ⟨B.dimension,B.spatial,B.metric,B.atlas,B.clock,B.timelike,P.embedding,P.onto,P.level,
      ?_,P.velocity⟩
    intro χ hχ v hv x hx a ha
    obtain ⟨A,hA⟩ := B.chart χ hχ _ hv _ hx a (by
      change W (v,x) ∈ _
      rw [← he' v hv]
      exact ha)
    refine ⟨⟨A.D,A.f,A.isOpen,A.smooth,?_,?_,A.invertible⟩,hA⟩
    · intro w hw y hy hy'
      rw [he' w hw]
      exact A.maps w hw y hy hy'
    · intro w hw y hy hy'
      rw [he' w hw]
      exact A.agrees w hw y hy hy'
  · have hh : P.homeo = R.homeo := by
      ext z
      exact he' z.1.val z.1.property z.2
    have hl : P.label = R.label := by unfold label; rw [hh]
    rw [hl]
    exact (hi R).1

end Temporal.Parametrization
end Curvature
