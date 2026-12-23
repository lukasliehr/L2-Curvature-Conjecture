import Curvature.Measure.SliceMeasurable.Interval
import Curvature.Recovery.Setting.Arrays
import Curvature.Recovery.Setting.Slab

/-!
# Slice norms, mixed norms and spacetime norms

Item (3) of `st:remainder-flux:setting`. The leaves of a slab are recorded with their inclusions,
their Riemannian volumes and the lapse. All norms are extended norms of the Euclidean length of an
array. The slice norm uses the leaf volume, with the essential supremum at the exponent `∞`. The
norm `‖U‖_p` is the ordinary supremum of the slice norms, and an intersection norm is a sum. The
mixed norm uses Lebesgue measure on the time interval. On a framed slab the slice norms of a Borel
array are Borel functions of time for every exponent. Integrals over a single time are zero, and
the spacetime norm belongs to the measure `n dμ_s ds` of the slab metric.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Level Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X volumeMeasure)
open SliceMeasurable (essSup_eq_iSup timeMeasure)

/-- The leaves of a slab with their inclusions and volumes, and the lapse of the slab. -/
structure Leaves (J : Time.Interval) (P : J → Type*) [∀ s, MeasurableSpace (P s)]
    (M : Type*) where
  map : ∀ s, P s → M
  measure : ∀ s, Measure (P s)
  lapse : M → ℝ

namespace Leaves

variable {J : Time.Interval} {P : J → Type*} [∀ s, MeasurableSpace (P s)] {M κ : Type*}
  [Fintype κ] (ℓ : Leaves J P M) {U V : M → κ → ℝ} {p q : ℝ≥0∞}

/-! ### Definitions -/

/-- The extended `L^p` norm on the leaf at the time `s`. -/
def slice (p : ℝ≥0∞) (U : M → κ → ℝ) (s : J) : ℝ≥0∞ :=
  eLpNorm (fun x => arrayNorm (U (ℓ.map s x))) p (ℓ.measure s)

/-- The norm `‖U‖_p`, the supremum over all times. -/
def sup (p : ℝ≥0∞) (U : M → κ → ℝ) : ℝ≥0∞ := ⨆ s, ℓ.slice p U s

/-- The norm `L^q_t L^p`, with Lebesgue measure on the interval. -/
def mixed (q p : ℝ≥0∞) (U : M → κ → ℝ) : ℝ≥0∞ := eLpNorm (ℓ.slice p U) q (timeMeasure J)

/-- The spacetime `L²` norm with the volume `n dμ_s ds`. -/
def bulk (U : M → κ → ℝ) : ℝ≥0∞ :=
  (∫⁻ s, ∫⁻ x, ‖arrayNorm (U (ℓ.map s x))‖ₑ ^ (2:ℝ) * ENNReal.ofReal (ℓ.lapse (ℓ.map s x))
    ∂ℓ.measure s ∂timeMeasure J) ^ (1/2:ℝ)

/-- The supremum over the slab. -/
def total (U : M → κ → ℝ) : ℝ≥0∞ := ⨆ s, ⨆ x, ‖arrayNorm (U (ℓ.map s x))‖ₑ

/-- Leaf integrals of Borel functions are Borel functions of time. -/
structure Borel [MeasurableSpace M] : Prop where
  map : ∀ s, Measurable (ℓ.map s)
  integral : ∀ f : M → ℝ≥0∞, Measurable f → Measurable fun s => ∫⁻ x, f (ℓ.map s x) ∂ℓ.measure s

/-- The leaves over a smaller interval. -/
def cut {K : Time.Interval} (h : K.carrier ⊆ J.carrier) :
    Leaves K (fun s => P (K.inclusion h s)) M where
  map s := ℓ.map (K.inclusion h s)
  measure s := ℓ.measure (K.inclusion h s)
  lapse := ℓ.lapse

/-! ### Measurability -/

section Measurable

variable {ℓ} [MeasurableSpace M]

/-- The slice norms of a Borel array are Borel in time, including the essential supremum. -/
theorem Borel.slice (h : ℓ.Borel) (hU : Measurable U) (p : ℝ≥0∞) :
    Measurable (ℓ.slice p U) := by
  have hm : Measurable fun z => ‖arrayNorm (U z)‖ₑ := (measurable_length hU).enorm
  rcases eq_or_ne p 0 with rfl | h₀
  · change Measurable fun s => eLpNorm (fun x => arrayNorm (U (ℓ.map s x))) 0 (ℓ.measure s)
    simp only [eLpNorm_exponent_zero,measurable_const]
  rcases eq_or_ne p ⊤ with rfl | h₁
  · refine measurable_of_Ioi fun c => ?_
    let A : Set M := {z | c < ‖arrayNorm (U z)‖ₑ}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hm
    have he : ℓ.slice ⊤ U ⁻¹' Ioi c =
        (fun s => ∫⁻ x, A.indicator 1 (ℓ.map s x) ∂ℓ.measure s) ⁻¹' Ioi 0 := by
      ext s
      have hi : ∫⁻ x, A.indicator 1 (ℓ.map s x) ∂ℓ.measure s =
          ℓ.measure s {x | ¬‖arrayNorm (U (ℓ.map s x))‖ₑ ≤ c} := by
        have hc : (fun x => A.indicator (1 : M → ℝ≥0∞) (ℓ.map s x)) =
            (ℓ.map s ⁻¹' A).indicator 1 := rfl
        rw [hc,lintegral_indicator_one (h.map s hA)]
        exact congrArg _ (by ext x; simp [A])
      rw [mem_preimage,mem_preimage,mem_Ioi,mem_Ioi,hi,pos_iff_ne_zero,Ne,Leaves.slice,
        eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,← not_le,not_iff_not]
      exact ⟨fun hc => ae_iff.mp ((ENNReal.ae_le_essSup _).mono fun _ hx => hx.trans hc),
        fun hc => essSup_le_of_ae_le c (ae_iff.mpr hc)⟩
    rw [he]
    exact h.integral _ (measurable_one.indicator hA) measurableSet_Ioi
  · change Measurable fun s => eLpNorm (fun x => arrayNorm (U (ℓ.map s x))) p (ℓ.measure s)
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ h₁]
    exact (h.integral _ (hm.pow_const p.toReal)).pow_const _

theorem Borel.cut (h : ℓ.Borel) {K : Time.Interval} (hK : K.carrier ⊆ J.carrier) :
    (ℓ.cut hK).Borel :=
  ⟨fun _ => h.map _,fun f hf =>
    (h.integral f hf).comp (measurable_subtype_coe.subtype_mk (p := (· ∈ J.carrier)))⟩

end Measurable

/-! ### Times and cuts -/

theorem time_univ (J : Time.Interval) : timeMeasure J univ = volume J.carrier := by
  rw [timeMeasure,(MeasurableEmbedding.subtype_coe J.connected.measurableSet).comap_apply,
    image_univ,Subtype.range_coe]

/-- A single time has measure zero. -/
theorem time_single (h : ¬Long J) : timeMeasure J = 0 := by
  have := subsingleton_of_not_long h
  refine Measure.measure_univ_eq_zero.mp ((time_univ J).trans ?_)
  exact (subsingleton_coe J.carrier).mp this |>.countable.measure_zero _

/-- All integrals over a single time are zero. -/
theorem single_time (h : ¬Long J) (q p : ℝ≥0∞) (U : M → κ → ℝ) :
    ℓ.mixed q p U = 0 ∧ ℓ.bulk U = 0 := by
  rw [mixed,bulk,time_single h,eLpNorm_measure_zero,lintegral_zero_measure,
    ENNReal.zero_rpow_of_pos (by norm_num)]
  exact ⟨rfl,rfl⟩

theorem slice_le_sup (p : ℝ≥0∞) (U : M → κ → ℝ) (s : J) : ℓ.slice p U s ≤ ℓ.sup p U :=
  le_iSup (ℓ.slice p U) s

/-- Over an interval of length at most one the supremum bounds every mixed norm. -/
theorem mixed_le_sup (hJ : volume J.carrier ≤ 1) (q p : ℝ≥0∞) (U : M → κ → ℝ) :
    ℓ.mixed q p U ≤ ℓ.sup p U := by
  refine (eLpNorm_le_of_ae_enorm_bound (C := ℓ.sup p U)
    (.of_forall fun s => ℓ.slice_le_sup p U s)).trans ?_
  rw [time_univ,smul_eq_mul]
  exact mul_le_of_le_one_right zero_le
    (ENNReal.rpow_le_one hJ (inv_nonneg.mpr ENNReal.toReal_nonneg))

variable {K : Time.Interval} (hK : K.carrier ⊆ J.carrier)

theorem slice_cut (p : ℝ≥0∞) (U : M → κ → ℝ) (s : K) :
    (ℓ.cut hK).slice p U s = ℓ.slice p U (K.inclusion hK s) := rfl

theorem sup_cut (p : ℝ≥0∞) (U : M → κ → ℝ) : (ℓ.cut hK).sup p U ≤ ℓ.sup p U :=
  iSup_le fun s => ℓ.slice_le_sup p U (K.inclusion hK s)

/-- The mixed norm on a smaller interval integrates over the times of this interval. -/
theorem mixed_cut (q p : ℝ≥0∞) (U : M → κ → ℝ) : (ℓ.cut hK).mixed q p U =
    eLpNorm (ℓ.slice p U) q ((timeMeasure J).restrict (Subtype.val ⁻¹' K.carrier)) := by
  have hJm := J.connected.measurableSet
  have hKm := K.connected.measurableSet
  have he : MeasurableEmbedding (K.inclusion hK) := by
    refine ⟨fun a b h => Subtype.ext (congrArg (fun u : J => u.val) h),
      measurable_subtype_coe.subtype_mk (p := (· ∈ J.carrier)),fun A hA => ?_⟩
    have : K.inclusion hK '' A = Subtype.val ⁻¹' (Subtype.val '' A) := by
      ext s
      exact ⟨by rintro ⟨u,hu,rfl⟩; exact ⟨u,hu,rfl⟩,
        fun ⟨u,hu,hs⟩ => ⟨u,hu,Subtype.ext hs⟩⟩
    rw [this]
    exact measurable_subtype_coe (hKm.subtype_image hA)
  have hm : (timeMeasure K).map (K.inclusion hK) =
      (timeMeasure J).restrict (Subtype.val ⁻¹' K.carrier) := by
    ext A hA
    rw [he.map_apply,Measure.restrict_apply hA,timeMeasure,timeMeasure,
      (MeasurableEmbedding.subtype_coe hKm).comap_apply,
      (MeasurableEmbedding.subtype_coe hJm).comap_apply]
    refine congrArg volume (Set.ext fun r => ?_)
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨K.inclusion hK s,⟨hs,s.property⟩,rfl⟩
    · rintro ⟨s,⟨hs,hs'⟩,rfl⟩
      exact ⟨⟨s.val,hs'⟩,hs,rfl⟩
  rw [← hm,he.eLpNorm_map_measure]
  rfl

theorem mixed_cut_le (q p : ℝ≥0∞) (U : M → κ → ℝ) :
    (ℓ.cut hK).mixed q p U ≤ ℓ.mixed q p U := by
  rw [mixed_cut]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ### Suprema -/

/-- For arrays that are continuous on the leaves the slab supremum is the supremum of the
essential suprema. -/
theorem sup_top [∀ s, TopologicalSpace (P s)] [∀ s, (ℓ.measure s).IsOpenPosMeasure]
    [∀ s, OpensMeasurableSpace (P s)] (hU : ∀ s, Continuous fun x => U (ℓ.map s x)) :
    ℓ.sup ⊤ U = ℓ.total U := by
  refine iSup_congr fun s => ?_
  rw [slice,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  have hc : Continuous fun x => arrayNorm (U (ℓ.map s x)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hU s)).pow 2)
  exact essSup_eq_iSup _ hc.enorm.lowerSemicontinuous

end Leaves

/-! ### The leaves of a framed slab -/

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)]
  [∀ s, SecondCountableTopology (P s)] {j : ∀ s, P s → M} (h : FramedSlab C J P j)

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The leaves of a framed slab with their Riemannian volumes. -/
def FramedSlab.leaves : Leaves J P M where
  map := j
  measure s := volumeMeasure (C.spatial (h.level s))
  lapse := lapse I g t

namespace FramedSlab

instance (s : J) : (h.leaves.measure s).IsOpenPosMeasure :=
  ((C.spatial (h.level s)).open_volume _).2

instance (s : J) : SigmaFinite (h.leaves.measure s) :=
  ((C.spatial (h.level s)).open_volume _).1

theorem volume_eq (hJ : Long J) (s : J) :
    h.leaves.measure s = (h.temporal hJ).sliceVolume b₃ s := rfl

variable [MeasurableSpace M] [BorelSpace M]

omit [∀ s, SecondCountableTopology (P s)] in
include h in
theorem map_embedding (s : J) : MeasurableEmbedding (j s) := by
  refine (h.level s).embedding.measurableEmbedding ?_
  rw [(h.level s).full]
  exact (isClosed_singleton.preimage C.clock.mdifferentiable.continuous).measurableSet

/-- Leaf integrals of Borel functions are Borel in time, also through the included caps. -/
theorem borel [SecondCountableTopology M] : h.leaves.Borel := by
  refine ⟨fun s => (h.map_embedding s).measurable,fun f hf => ?_⟩
  by_cases hJ : Long J
  · have hm := ((h.temporal hJ).measurable_lintegral_slice b₃ hf).comp
      (measurable_subtype_coe : Measurable (Subtype.val : J → ℝ))
    refine (congrArg Measurable (funext fun s => ?_)).mp hm
    exact (h.temporal hJ).lintegral_slice b₃ s hf
  · have := subsingleton_of_not_long hJ
    exact Subsingleton.measurable

/-- The slice norms of a smooth array are Borel functions of time. -/
theorem measurable_slice [SecondCountableTopology M] {κ : Type*} [Fintype κ] {U : M → κ → ℝ}
    (hU : SmoothArray I U) (p : ℝ≥0∞) : Measurable (h.leaves.slice p U) :=
  h.borel.slice hU.measurable p

/-- The slice norm for the leaf measure on the slab. -/
theorem slice_eq (hJ : Long J) {κ : Type*} [Fintype κ] (U : M → κ → ℝ) (p : ℝ≥0∞) (s : J) :
    h.leaves.slice p U s =
      eLpNorm (fun z => arrayNorm (U z)) p ((h.temporal hJ).slice b₃ s) := by
  rw [(h.temporal hJ).slice_eq b₃ s,(h.map_embedding s).eLpNorm_map_measure]
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The supremum over the slab is the supremum over the manifold. -/
theorem total_eq (hJ : Long J) {κ : Type*} [Fintype κ] (U : M → κ → ℝ) :
    h.leaves.total U = ⨆ p, ‖arrayNorm (U p)‖ₑ := by
  refine le_antisymm (iSup_le fun s => iSup_le fun x => le_iSup (fun p => ‖arrayNorm (U p)‖ₑ) _)
    (iSup_le fun p => ?_)
  let s : J := ⟨t p,h.values hJ p⟩
  obtain ⟨x,hx⟩ : p ∈ range (j s) := by
    rw [(h.level s).full]
    rfl
  have hs := le_iSup₂ (f := fun s x => ‖arrayNorm (U (h.leaves.map s x))‖ₑ) s x
  rwa [show h.leaves.map s x = p from hx] at hs

variable [SecondCountableTopology M] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (a : OrthonormalBasis ι ℝ E) {κ : Type*} [Fintype κ] {U V : M → κ → ℝ}

/-- The spacetime norm is the `L²` norm for the volume of the slab metric. -/
theorem bulk_eq (hJ : Long J) (hU : Measurable U) :
    h.leaves.bulk U = eLpNorm (fun p => arrayNorm (U p)) 2 ((h.temporal hJ).dV a) := by
  have hm : Measurable fun z => ‖arrayNorm (U z)‖ₑ ^ (2:ℝ) :=
    (measurable_length hU).enorm.pow_const _
  have hw : Measurable fun z => ‖arrayNorm (U z)‖ₑ ^ (2:ℝ) * ENNReal.ofReal (lapse I g t z) :=
    hm.mul (h.temporal hJ).lapse_continuous.measurable.ennreal_ofReal
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,Leaves.bulk,
    ENNReal.toReal_ofNat,(h.temporal hJ).coarea a b₃ hm,
    ← lintegral_subtype_comap J.connected.measurableSet]
  refine congrArg (· ^ (1/2:ℝ)) (lintegral_congr fun s => ?_)
  exact ((h.temporal hJ).lintegral_slice b₃ s hw).symm

/-- Mixed norms depend only on the almost everywhere class of the array. -/
theorem mixed_congr (hJ : Long J) (hUV : ∀ᵐ p ∂(h.temporal hJ).dV a, U p = V p) (q p : ℝ≥0∞) :
    h.leaves.mixed q p U = h.leaves.mixed q p V := by
  obtain ⟨A,hA,hAm,hA₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hUV)
  have h₀ := ((h.temporal hJ).null_iff a b₃ A).mp hA₀
  have hm : Measurable fun s : J => (h.temporal hJ).slice b₃ s A :=
    (Measure.measurable_coe hAm).comp
      (((h.temporal hJ).measurable_slice b₃).comp measurable_subtype_coe)
  rw [(h.temporal hJ).joint_apply b₃ hAm,← lintegral_subtype_comap J.connected.measurableSet,
    lintegral_eq_zero_iff hm] at h₀
  refine eLpNorm_congr_ae (h₀.mono fun s hs => ?_)
  have hz : h.leaves.measure s (j s ⁻¹' A) = 0 :=
    ((h.temporal hJ).slice_apply b₃ s hAm).symm.trans hs
  have he : ∀ᵐ x ∂h.leaves.measure s, U (j s x) = V (j s x) :=
    ae_iff.mpr (measure_mono_null (fun x hx => hA hx) hz)
  exact eLpNorm_congr_ae (he.mono fun x hx => congrArg arrayNorm hx)

end FramedSlab

end Slab

end Curvature.Recovery
