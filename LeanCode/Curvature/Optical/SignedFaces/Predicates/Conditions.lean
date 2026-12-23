import Curvature.Atoms.Setting.Tensors
import Curvature.Connection.Setting.Projection
import Curvature.DivCurl.Notation.Geometry
import Curvature.Geometry.GlobalChart.Leaf
import Curvature.Optical.SignedFaces.Predicates.Frame
import Curvature.Optical.SignedFaces.Predicates.Slices

/-!
# The trace predicates for one face of a fixed phase

Let a face of a framed slab have the image of a level set of a fixed signed optical phase. The
estimates of the fixed trace theorem give (H2), (H3), (H4) and (H5) of `st:bobo6:setting` with its
constant alone. In (H3) the two suprema are essential, so the slice estimate is used at almost
every time and integrated with the weight of the face. This is a part of `st:fd149-2:predicates`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Atoms.Face

open Harmonic (X)
open Temporal (Leaf inclusion)
open Angular (Sphere planeAt)
open Optical (FixedPhase)
open Optical.FixedPhase (traceConstant)
open Optical.Section.Critical (GradientConstant HalfConstant Magnitude)

local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "r3" => (EuclideanSpace.basisFun (Fin 3) ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M} {J : Time.Domain} {t : M → ℝ} {a b : ℝ}
    {o o' : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (F : FramedSlab g J t a b o') (H : Face g J t b)

section Arrays

variable {ι : Type*} {m n : ℕ} (u : SliceArray J t ι m n)

theorem component_leaf (i : ι) (w : Tensor.Index (Fin 3) m n) (s : J) (p : Leaf J t s) :
    F.component u i w p.val = Tensor.components (F.leafFrame s p) m n (u s i p) w := by
  obtain ⟨q,hq⟩ := p
  have he : s = ⟨t q,F.slab.values q⟩ := Subtype.ext hq.symm
  subst he
  rfl

theorem arrayLength_leaf [Fintype ι] (s : J) (p : Leaf J t s) : F.arrayLength u p.val =
    ENNReal.ofReal (√(∑ i, (F.slab.level s).spatial.tensorNorm (u s i p) ^ 2)) := by
  obtain ⟨q,hq⟩ := p
  have he : s = ⟨t q,F.slab.values q⟩ := Subtype.ext hq.symm
  subst he
  rfl

theorem arrayLength_components [Fintype ι] (p : M) : F.arrayLength u p =
    ENNReal.ofReal (√(∑ i, ∑ w, F.component u i w p ^ 2)) := by
  refine congrArg ENNReal.ofReal (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_))
  let r : J := ⟨t p,F.slab.values p⟩
  rw [DivCurl.tensorNorm_components (F.slab.level r).spatial
    ⟨F.leafFrame r ⟨p,rfl⟩,fun i k => (F.leaf_frame r ⟨p,rfl⟩ i k).2⟩ (u r i),DivCurl.arrayNorm_sq]
  rfl

variable {u} (hu : H.SmoothArray F u)
include hu

/-- The components are smooth on each leaf of the strip. -/
theorem component_smooth (s : J) (hs : s.val ∈ Icc H.birth.val b) (i : ι)
    (w : Tensor.Index (Fin 3) m n) : ContMDiff S 𝓘(ℝ,ℝ) ∞
      fun p : Leaf J t s => Tensor.components (F.leafFrame s p) m n (u s i p) w := by
  let D := Time.Domain.closedInterval H.before
  have hD : D.carrier ⊆ J.carrier :=
    (Icc_subset_Icc_left (H.birth_le F)).trans F.slab.interval.ge
  let C := TimeCut.restrict F.slab.space (K := D) hD
  letI := C.charts
  let κ : Leaf J t s → TimeCut.Cut t D := fun p => ⟨p.val,by
    change t p.val ∈ Icc H.birth.val b
    rw [p.property]
    exact hs⟩
  have hκ : ContMDiff S A ∞ κ := C.corestrict le_rfl (F.slab.level s).smooth
  exact ((Coarea.scalar_contMDiff (hu i w)).comp hκ).congr fun p =>
    (component_leaf F u i w s p).symm

theorem tensor_regular (s : J) (hs : s.val ∈ Icc H.birth.val b) (i : ι) :
    Tensor.RegularOn Initial.basis ∞ (u s i) univ :=
  Optical.Section.Critical.regular_of_frame (F.slab.level s).spatial.toSmoothMetric
    (e := F.leafFrame s) (fun p i k => (F.leaf_frame s p i k).2)
    (fun i => by
      have h := F.setting.smooth_leafE (F.slab.connection_level s) i
      have he : (fun p => F.leafFrame s p i) = F.setting.leafE S (inclusion J t s) i :=
        funext fun p => F.setting.leafFrame_apply (F.slab.connection_level s) p i
      rw [he]
      exact h)
    (H.component_smooth F hu s hs i) Initial.basis

/-- The length of the array along the face is continuous. -/
theorem arrayLength_continuous [Fintype ι] (hr : ∀ q, t (H.j q) ∈ Icc H.birth.val b) :
    Continuous (F.arrayLength u ∘ H.j) := by
  let D := Time.Domain.closedInterval H.before
  have hD : D.carrier ⊆ J.carrier :=
    (Icc_subset_Icc_left (H.birth_le F)).trans F.slab.interval.ge
  let C := TimeCut.restrict F.slab.space (K := D) hD
  letI := C.charts
  let κ : H.carrier → TimeCut.Cut t D := fun q => ⟨H.j q,hr q⟩
  have hκ : Continuous κ := H.face.smooth.continuous.subtype_mk _
  have he : F.arrayLength u ∘ H.j = fun q =>
      ENNReal.ofReal (√(∑ i, ∑ w, F.component u i w (κ q).val ^ 2)) :=
    funext fun q => arrayLength_components F u (H.j q)
  rw [he]
  refine ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun w _ => ?_
  exact ((Coarea.scalar_contMDiff (hu i w)).continuous.comp hκ).pow 2

end Arrays

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

omit [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- A bound of the sections at almost every time integrates over a short face. -/
theorem face_ae {W : H.carrier → ℝ≥0∞} (hW : Measurable W) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    (hl : b - H.birth.val ≤ 1) (hn : ∀ q, lapse A g t (H.j q) ≤ 1) {B : ℝ≥0∞}
    (hB : ∀ᵐ s ∂(volume.restrict (Icc H.birth.val b)),
      eLpNorm (W ∘ (Subtype.val : Section (t ∘ H.j) s → H.carrier)) p (H.face.area s) ≤ B) :
    eLpNorm W p H.face.faceMeasure ≤ B := by
  have h₀ : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
  have key : ∫⁻ q, ‖W q‖ₑ ^ p.toReal ∂H.face.faceMeasure ≤ B ^ p.toReal := by
    rw [(H.face.disintegrate (hW.enorm.pow_const _)).2]
    calc ∫⁻ s in Icc H.birth.val b, ∫⁻ q, ‖W q.val‖ₑ ^ p.toReal *
          ENNReal.ofReal (lapse A g t (H.j q.val)) ∂H.face.area s
        ≤ ∫⁻ s in Icc H.birth.val b, B ^ p.toReal := by
          refine lintegral_mono_ae ?_
          filter_upwards [hB] with s hs
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp'] at hs
          have h₁ := ENNReal.rpow_le_rpow hs h₀.le
          rw [← ENNReal.rpow_mul,one_div_mul_cancel h₀.ne',ENNReal.rpow_one] at h₁
          refine le_trans (lintegral_mono fun q => ?_) h₁
          exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hn q.val))
      _ = B ^ p.toReal * ENNReal.ofReal (b - H.birth.val) := by
          rw [setLIntegral_const,Real.volume_Icc]
      _ ≤ B ^ p.toReal := mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr hl)
  refine (ENNReal.rpow_le_rpow key (by positivity)).trans ?_
  rw [← ENNReal.rpow_mul,mul_one_div_cancel h₀.ne',ENNReal.rpow_one]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] {Φ : ℝ × N → M}
    {σ : ℝ} {φ : M × Sphere → ℝ} {K : ℝ}
    (h : FixedPhase (V := X) A g J t (Leaf J t) (inclusion J t) o Φ σ φ a b K)
    (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {v : ℝ}
    (hr : range H.j = {p | t p ∈ Icc H.birth.val b ∧ φ (p,θ) = v}) (S₁ S₂ : ℝ)

include h θ e hr

omit [SecondCountableTopology M] in
/-- The trace at birth of a smooth function with finite slice norms. -/
theorem half_finite [∀ s : J, SecondCountableTopology (Leaf J t s)] {f : Leaf J t H.birth → ℝ}
    (hf : ContMDiff S 𝓘(ℝ,ℝ) ∞ f)
    (h₂ : eLpNorm f 2 (h.sliceVolume r3 H.birth) < ⊤)
    (h₃ : eLpNorm (gradientLength (g := g) H.birth f) 2 (h.sliceVolume r3 H.birth) < ⊤) :
    ∃ r : ℝ, H.trace f r ∧ ENNReal.ofReal r ≤ ENNReal.ofReal (traceConstant S₁ S₂ K) *
      (eLpNorm f 2 (h.sliceVolume r3 H.birth) +
        eLpNorm (gradientLength (g := g) H.birth f) 2 (h.sliceVolume r3 H.birth)) := by
  have key := h.half_trace θ e r3 H.birth v hf (S₁ := S₁) (S₂ := S₂)
  rw [← gradientLength_eq h H.birth f] at key
  have hfin : ((h.leafChart H.birth θ e).chart v).half f < ⊤ :=
    key.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h₂,h₃⟩))
  refine ⟨(((h.leafChart H.birth θ e).chart v).half f).toReal,
    (H.trace_leaf h θ e hr f _).mpr ⟨ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal hfin.ne).symm⟩,?_⟩
  rw [ENNReal.ofReal_toReal hfin.ne]
  exact key

/-- The condition (H4) with the constant of the fixed traces. -/
theorem half_condition : H.H4 F (traceConstant S₁ S₂ K) := by
  intro f hf hc
  have hg := h.slab.slice_metric H.birth
  haveI : ∀ s : J, SecondCountableTopology (Leaf J t s) := fun s =>
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  haveI : IsLocallyFiniteMeasure (h.sliceVolume r3 H.birth) :=
    (hg.toSmoothMetric.volumeMeasure_properties r3).1
  refine H.half_finite h θ e hr S₁ S₂ hf (hf.continuous.memLp_of_hasCompactSupport hc).2 ?_
  rw [gradientLength_eq h H.birth f,show CoordinateDensity.differentialLength _ f =
    hg.differentialNorm f from funext (GlobalChart.differentialLength_eq hg f)]
  exact ((hg.continuous_differentialNorm (hf.of_le (by simp))).memLp_of_hasCompactSupport
    (hg.differentialNorm_compactSupport hc)).2

/-- The condition (H5) with the constant of the fixed traces. -/
theorem four_condition : H.H5 F (traceConstant S₁ S₂ K) := by
  intro s hs f hf h₆ _
  haveI : ∀ s : J, SecondCountableTopology (Leaf J t s) := fun s =>
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have key := h.four_trace θ e r3 s v hf (S₁ := S₁) (S₂ := S₂) h₆.2
  rw [← gradientLength_eq h s f] at key
  rw [H.norm_leaf h θ e hr s ⟨hs,(h.interval.le s.property).2⟩]
  exact key

variable {S₁ S₂}

/-- The condition (H3) with the constant of the fixed traces. -/
theorem array_condition (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂) :
    H.H3 F (traceConstant S₁ S₂ K) := by
  intro p hp ι _ m n u hu
  haveI : ∀ s : J, SecondCountableTopology (Leaf J t s) := fun s =>
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hp₀ : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
  have hp₁ : p ≠ ⊤ := by rcases hp with rfl | rfl <;> norm_num
  have hp₂ : 2 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hp₃ : p ≤ 4 := by rcases hp with rfl | rfl <;> norm_num
  have hj (q : H.carrier) : t (H.j q) ∈ Icc H.birth.val b := (hr.subset (mem_range_self q)).1
  have hb : b - H.birth.val ≤ 1 :=
    (sub_le_sub_left (H.birth_le F) b).trans h.short
  refine H.face_ae (H.arrayLength_continuous F hu hj).measurable hp₀ hp₁ hb
    (fun q => (h.lapse_mem _).2) ?_
  have hslice (w : M → ℝ≥0∞) : ∀ᵐ s ∂(volume.restrict (Icc H.birth.val b)),
      eLpNorm w 2 (F.slab.slab.slice r3 s) ≤ F.mixedOn (Icc H.birth.val b) ⊤ 2 w := by
    rw [FramedSlab.mixedOn,eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  filter_upwards [hslice (F.arrayLength (F.arrayDerivative u)),hslice (F.arrayLength u),
    ae_restrict_mem measurableSet_Icc] with s hs₁ hs₂ hs
  let s' : J := ⟨s,h.interval ▸ ⟨(H.birth_le F).trans hs.1,hs.2⟩⟩
  have hm (w : M → ℝ≥0∞) : eLpNorm w 2 (F.slab.slab.slice r3 s) =
      eLpNorm (w ∘ inclusion J t s') 2 (h.sliceVolume r3 s') := by
    have he : MeasurableSet (range (inclusion J t s')) := by
      rw [h.slab.levels]
      exact h.slab.clock.continuous.measurable (measurableSet_singleton _)
    have hs' := F.slab.slab.slice_eq r3 s'
    rw [show F.slab.slab.slice r3 s = F.slab.slab.slice r3 s'.val from rfl,hs']
    exact ((h.slab.embedding s').measurableEmbedding he).eLpNorm_map_measure
  have hmag := Optical.Section.Critical.magnitude_sum fun i =>
    Optical.Section.Critical.tensor_magnitude (h.slab.slice_metric s')
      (H.tensor_regular F hu s' hs i)
  have hn {k l : ℕ} (w : SliceArray J t ι k l) (q : ℝ≥0∞) (μ : Measure (Leaf J t s')) :
      eLpNorm (F.arrayLength w ∘ inclusion J t s') q μ = eLpNorm (fun p : Leaf J t s' =>
        √(∑ i, (F.slab.level s').spatial.tensorNorm (w s' i p) ^ 2)) q μ := by
    refine eLpNorm_congr_enorm_ae (Eventually.of_forall fun p => ?_)
    rw [Function.comp_apply,show inclusion J t s' p = p.val from rfl,arrayLength_leaf F w s' p,
      enorm_eq_self,Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
  have key := (h.magnitude_trace θ e r3 s' v h₁ h₂ hmag).2 p hp₂ hp₃
  have hL : eLpNorm ((F.arrayLength u ∘ H.j) ∘ (Subtype.val : Section (t ∘ H.j) s → H.carrier)) p
      (H.face.area s) = eLpNorm ((fun p : Leaf J t s' =>
        √(∑ i, (F.slab.level s').spatial.tensorNorm (u s' i p) ^ 2)) ∘ H.leafMap s') p
          (H.face.area s'.val) := by
    refine eLpNorm_congr_enorm_ae (Eventually.of_forall fun q => ?_)
    change ‖F.arrayLength u (H.leafMap s' q).val‖ₑ = _
    rw [arrayLength_leaf F u s' (H.leafMap s' q),enorm_eq_self,
      ← Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  rw [hm,hn] at hs₁ hs₂
  rw [hL,H.norm_leaf h θ e hr s' hs]
  refine key.trans (mul_le_mul_right ?_ _)
  rw [add_comm]
  exact add_le_add hs₁ hs₂

end Curvature.Atoms.Face
