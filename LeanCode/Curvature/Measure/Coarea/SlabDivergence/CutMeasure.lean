import Curvature.Measure.Coarea.SlabDivergence.Cut

/-!
# Volumes of the restricted slab

Step 1 of `st:coarea:slab-divergence`. The levels of the restricted slab
carry the same induced metrics, hence the same measures. By the coarea
formula the volume of the restricted slab is the restriction of the ambient
volume to the time interval.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea.TemporalSlab

open Harmonic (X)
open TimeCut (Cut)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {K J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := X) I g J t P j) (hK : K.carrier ⊆ J.carrier)
    [IsManifold I ∞ M] (C : TimeCut.Structure I t K)

theorem cut_metric (s : K) : letI := C.charts
    inducedField S R (h.cutLevel hK s) (C.metric g) =
      inducedField S I (j (K.inclusion hK s)) g := by
  letI := C.charts
  funext x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hd : mfderiv S I (j (K.inclusion hK s)) x =
      (mfderiv R I Subtype.val (h.cutLevel hK s x)).comp (mfderiv S R (h.cutLevel hK s) x) :=
    mfderiv_comp x (C.smooth.mdifferentiable (by simp) _)
      (((h.cut hK C).smooth s).mdifferentiable (by simp) x)
  exact congrArg₂ (fun a b => g (j _ x) a b) (DFunLike.congr_fun hd u).symm
    (DFunLike.congr_fun hd v).symm

variable [∀ r, IsManifold S ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
    (a : OrthonormalBasis ι ℝ E) (a' : OrthonormalBasis ι' ℝ TimeCut.Model)
    (b : OrthonormalBasis κ ℝ X)

theorem cut_sliceVolume (s : K) : letI := C.charts
    letI := C.manifold
    (h.cut hK C).sliceVolume b s = h.sliceVolume b (K.inclusion hK s) := by
  letI := C.charts
  letI := C.manifold
  have hc {G G' : BilinearField S (P (K.inclusion hK s))} (hG : SmoothMetric S G)
      (hG' : SmoothMetric S G') (he : G = G') : hG.volumeMeasure b = hG'.volumeMeasure b := by
    subst he
    rfl
  exact hc _ _ (h.cut_metric hK C s)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

/-- The volume of the restricted slab. -/
theorem cut_volume : letI := C.charts
    letI := C.manifold
    Measure.map Subtype.val ((h.cut hK C).dV a') = (h.dV a).restrict (t ⁻¹' K.carrier) := by
  letI := C.charts
  letI := C.manifold
  let b := stdOrthonormalBasis ℝ X
  have hm : MeasurableSet (t ⁻¹' K.carrier) :=
    K.connected.measurableSet.preimage h.clock.continuous.measurable
  apply Measure.ext_of_lintegral
  intro f hf
  have hn := h.lapse_continuous.measurable.ennreal_ofReal
  have hn' := (h.cut hK C).lapse_continuous.measurable.ennreal_ofReal
  have hf' : Measurable fun p : Cut t K => f p.val := hf.comp measurable_subtype_coe
  rw [lintegral_map hf measurable_subtype_coe,(h.cut hK C).coarea a' b hf',
    ← lintegral_indicator hm,h.coarea a b (hf.indicator hm)]
  let F (r : ℝ) := ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r
  have h₁ : ∀ r ∈ J.carrier, ∫⁻ p, (t ⁻¹' K.carrier).indicator f p *
      ENNReal.ofReal (lapse I g t p) ∂h.slice b r = K.carrier.indicator F r := by
    intro r hr
    refine (h.lintegral_slice b ⟨r,hr⟩ ((hf.indicator hm).mul hn)).trans ?_
    by_cases hr' : r ∈ K.carrier
    · rw [indicator_of_mem hr']
      refine Eq.trans ?_ (h.lintegral_slice b ⟨r,hr⟩ (hf.mul hn)).symm
      refine lintegral_congr fun x => ?_
      change (t ⁻¹' K.carrier).indicator f (j _ x) * _ = _
      rw [indicator_of_mem (by rw [mem_preimage,h.level]; exact hr')]
      rfl
    · rw [indicator_of_notMem hr']
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      change (t ⁻¹' K.carrier).indicator f (j _ x) * _ = _
      rw [indicator_of_notMem (by rw [mem_preimage,h.level]; exact hr'),zero_mul]
  have h₂ : ∀ r ∈ K.carrier, ∫⁻ p : Cut t K, f p.val * ENNReal.ofReal
      (lapse R (C.metric g) (t ∘ Subtype.val) p) ∂(h.cut hK C).slice b r = F r := by
    intro r hr
    refine ((h.cut hK C).lintegral_slice b ⟨r,hr⟩ (hf'.mul hn')).trans ?_
    rw [h.cut_sliceVolume hK C b]
    refine Eq.trans ?_ (h.lintegral_slice b ⟨r,hK hr⟩ (hf.mul hn)).symm
    refine lintegral_congr fun x => ?_
    change f _ * ENNReal.ofReal (lapse R (C.metric g) (t ∘ Subtype.val) _) = _
    rw [C.lapse h.metric h.clock]
    rfl
  rw [setLIntegral_congr_fun K.connected.measurableSet h₂,
    setLIntegral_congr_fun J.connected.measurableSet h₁,
    lintegral_indicator K.connected.measurableSet,
    Measure.restrict_restrict K.connected.measurableSet,inter_eq_left.mpr hK]

theorem integral_cut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) :
    letI := C.charts
    letI := C.manifold
    (∫ p : Cut t K, f p.val ∂(h.cut hK C).dV a') = ∫ p in t ⁻¹' K.carrier, f p ∂h.dV a := by
  letI := C.charts
  letI := C.manifold
  have hm : MeasurableSet (t ⁻¹' K.carrier) :=
    K.connected.measurableSet.preimage h.clock.continuous.measurable
  rw [← h.cut_volume hK C a a']
  exact ((MeasurableEmbedding.subtype_coe hm).integral_map _).symm

theorem integrable_cut {F : Type*} [NormedAddCommGroup F] {f : M → F} :
    letI := C.charts
    letI := C.manifold
    Integrable (fun p : Cut t K => f p.val) ((h.cut hK C).dV a') ↔
      IntegrableOn f (t ⁻¹' K.carrier) (h.dV a) := by
  letI := C.charts
  letI := C.manifold
  have hm : MeasurableSet (t ⁻¹' K.carrier) :=
    K.connected.measurableSet.preimage h.clock.continuous.measurable
  rw [IntegrableOn,← h.cut_volume hK C a a']
  exact ((MeasurableEmbedding.subtype_coe hm).integrable_map_iff).symm

end Curvature.Coarea.TemporalSlab
