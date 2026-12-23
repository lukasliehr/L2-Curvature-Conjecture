import Curvature.Measure.Coarea.SlabDivergence.Extension
import Curvature.Measure.Coarea.SlabDivergence.Global
import Curvature.Measure.Coarea.SlabDivergence.CutMeasure
import Curvature.Introduction.Development.Slabs.Basic
import Mathlib.Analysis.Convex.Measure

/-!
# The divergence theorem on a slab

`st:coarea:slab-divergence`. The compact slab `A = t⁻¹[t₁,t₂]` is a manifold
whose boundary is the union of its caps. A section over `A` which is C¹ up
to the caps and has compact support satisfies the divergence formula with
the lapse in the cap terms. If the lapse is C¹ up to the caps, the field
divided by the lapse gives the formula for the product measure.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea.TemporalSlab

open Harmonic (X)
open TimeCut (Cut)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

theorem interval_subset {J : Time.Domain} {t₁ t₂ : J} (hs : t₁.val < t₂.val) :
    (Time.Domain.closedInterval hs).carrier ⊆ J.carrier :=
  J.connected.out t₁.property t₂.property

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := X) I g J t P j)
    [IsManifold I ∞ M] [∀ r, IsManifold S ∞ (P r)]
    (hatlas : HasChartExtensions I I (id : M → M)) {t₁ t₂ : J} (hs : t₁.val < t₂.val)

include h hatlas hs in
/-- The compact slab is a manifold with boundary the union of its caps. -/
theorem slab_manifold : ∃ C : TimeCut.Structure I t (Time.Domain.closedInterval hs),
    h.CapCharts (interval_subset hs) C ∧ letI := C.charts
    ∀ p : Cut t (Time.Domain.closedInterval hs),
      (R).IsBoundaryPoint p ↔ p.val ∈ range (j t₁) ∪ range (j t₂) := by
  obtain ⟨C,hC⟩ := h.exists_cut (interval_subset hs) hatlas
  refine ⟨C,hC,?_⟩
  letI := C.charts
  intro p
  rw [C.boundary p,(Time.Domain.closedInterval hs).ends_iff,mem_union,h.levels,h.levels,
    mem_setOf_eq,mem_setOf_eq]
  change IsLeast (Icc t₁.val t₂.val) (t p.val) ∨ IsGreatest (Icc t₁.val t₂.val) (t p.val) ↔ _
  constructor
  · rintro (he|he)
    · exact .inl (he.unique (isLeast_Icc hs.le))
    · exact .inr (he.unique (isGreatest_Icc hs.le))
  · rintro (he|he)
    · rw [he]
      exact .inl (isLeast_Icc hs.le)
    · rw [he]
      exact .inr (isGreatest_Icc hs.le)

theorem cut_timeFlux {K : Time.Domain} (C : TimeCut.Structure I t K)
    (hg : IsLorentzian I g) (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t) (V : ∀ p : M, TangentSpace I p)
    (p : Cut t K) : letI := C.charts
    timeFlux R (C.metric g) (t ∘ Subtype.val) (C.pull V) p = timeFlux I g t V p.val := by
  letI := C.charts
  have hd : mvfderiv R (t ∘ Subtype.val) p (C.pull V p) =
      mvfderiv I t p.val (mfderiv R I Subtype.val p (C.pull V p)) :=
    mfderiv_comp_apply p (ht.mdifferentiable one_ne_zero p.val)
      (C.smooth.mdifferentiable (by simp) p) _
  rw [timeFlux,timeFlux,C.lapse hg ht,hd,C.push_pull]

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ X)
    {V : ∀ p : M, TangentSpace I p} {L : Set M} (hL : IsCompact L)

include h hatlas hL hs in
/-- **Lemma** `st:coarea:slab-divergence`, first formula. -/
theorem slab_divergence (hV : IsC1FieldOn I (t ⁻¹' Icc t₁.val t₂.val) V)
    (h₀ : ∀ p ∈ t ⁻¹' Icc t₁.val t₂.val, p ∉ L → V p = 0) :
    IntegrableOn (divergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V) (t ⁻¹' Icc t₁.val t₂.val)
      (h.dV a) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val →
      Integrable (fun q => lapse I g t (j r q) * mvfderiv I t (j r q) (V (j r q)))
        (h.sliceVolume b r)) ∧
    ∫ p in t ⁻¹' Icc t₁.val t₂.val, divergenceOn I g (t ⁻¹' Icc t₁.val t₂.val) V p ∂h.dV a =
      (∫ q, lapse I g t (j t₂ q) * mvfderiv I t (j t₂ q) (V (j t₂ q)) ∂h.sliceVolume b t₂) -
        ∫ q, lapse I g t (j t₁ q) * mvfderiv I t (j t₁ q) (V (j t₁ q)) ∂h.sliceVolume b t₁ := by
  let K := Time.Domain.closedInterval hs
  have hK : K.carrier ⊆ J.carrier := interval_subset hs
  obtain ⟨C,hC,-⟩ := h.slab_manifold hatlas hs
  letI := C.charts
  letI := C.manifold
  let h' := h.cut hK C
  let D := divergenceOn I g (t ⁻¹' K.carrier) V
  let a' := EuclideanSpace.basisFun (Fin 4) ℝ
  let bot : K := ⟨t₁.val,left_mem_Icc.mpr hs.le⟩
  let top : K := ⟨t₂.val,right_mem_Icc.mpr hs.le⟩
  have hc : IsCompact ((Subtype.val : Cut t K → M) ⁻¹' L) :=
    ((isClosed_Icc.preimage h.clock.continuous).isClosedEmbedding_subtypeVal).isCompact_preimage hL
  have hz (p : Cut t K) (hp : p ∉ (Subtype.val : Cut t K → M) ⁻¹' L) : C.pull V p = 0 := by
    rw [TimeCut.Structure.pull,h₀ p.val p.property hp]
    exact map_zero _
  have hface (s : K) (hs' : s.val ∈ K.ends) (x : P (K.inclusion hK s)) :
      ∃ χ, FaceChart (t ∘ Subtype.val) (h.cutLevel hK s) s.val (h.cutLevel hK s x) χ := by
    obtain ⟨⟨χ,hχ,hsrc,he⟩,hf⟩ := hC s hs' x
    exact ⟨χ,hχ,hsrc,he,hf⟩
  obtain ⟨h₁,h₂,h₃⟩ := h'.capped_divergence a' b (C.pull_regular hV) C.atlas hface
    (bot := bot) (top := top) (isLeast_Icc hs.le) (isGreatest_Icc hs.le) hc hz
  have hfr : volume (frontier (range R)) = 0 := (R).convex_range.addHaar_frontier volume
  have hdiv (p : Cut t K) : divergence h'.metric.toSmoothMetric (C.pull V) p = D p.val :=
    (C.divergenceOn_pull h.metric hV p).symm
  have hdiv' : divergence h'.metric.toSmoothMetric (C.pull V) = fun p => D p.val := funext hdiv
  have hvol : h'.metric.toSmoothMetric.volumeMeasure a' = h'.dV a' := (h'.dV_eq a' hfr).symm
  rw [hdiv',hvol] at h₁ h₃
  have hfl (s : K) : (fun q => timeFlux R (C.metric g) (t ∘ Subtype.val) (C.pull V)
      (h.cutLevel hK s q)) = fun q => timeFlux I g t V (j (K.inclusion hK s) q) :=
    funext fun q => cut_timeFlux C h.metric h.clock V _
  have hsl (s : K) : h'.sliceVolume b s = h.sliceVolume b (K.inclusion hK s) :=
    h.cut_sliceVolume hK C b s
  refine ⟨(h.integrable_cut hK C a a').mp h₁,fun r hr => ?_,?_⟩
  · have := h₂ ⟨r.val,hr⟩
    rw [hfl,hsl] at this
    exact this
  · rw [hfl,hfl,hsl,hsl,h.integral_cut hK C a a' D] at h₃
    exact h₃

end Curvature.Coarea.TemporalSlab
