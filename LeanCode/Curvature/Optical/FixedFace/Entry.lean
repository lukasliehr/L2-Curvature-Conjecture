import Curvature.Optical.FixedFace.Data
import Curvature.Optical.Lapse.Bounds.Lengths
import Curvature.Optical.Lapse.Bounds.Low
import Curvature.Optical.ShortNull.Trace
import Curvature.Geometry.GlobalChart.Leaf

/-!
# Section and bulk bounds for the connection entries

Lemma `st:fd109-1:entry-cap`. Each slice map is a leaf chart, so the trace lemma bounds the half
norm and the area norms of a smooth scalar entry by its leaf norm and that of its three frame
derivatives. The entries of k, of `d log n` and of A and their frame derivatives are subarrays of
the connection and its derivatives. Integration in time gives the bulk bounds, since `n ≤ 1`.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open DivCurl (arrayNorm)
open Harmonic (volumeMeasure)
open Heat.Plane (X)
open Lapse.Framed (len)
open ShortNull (flatHalf)

/-- The constant of the three trace bounds on a leaf chart of constant K. -/
def traceCost (K : ℝ) : ℝ := 2^(-(1/2:ℝ)) * K ^ (5/4:ℝ) + 2^(-(1/2:ℝ)) * K ^ (7/4:ℝ) +
  (4 * Sobolev.S₃^3)^(1/4:ℝ) * K ^ (3/2:ℝ)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η}

/-! ## The three connection arrays on a leaf -/

section Leaf

variable {t : ℝ} (ht : t ∈ Icc 0 S)

/-- The nine entries `k(e_i,e_j)`. -/
abbrev secondEntries (B : Lapse.Data S Λ η) (p : Fin 3 × Fin 3) := B.kk p.1 p.2

/-- All first frame derivatives of an array. -/
abbrev frameDerivative (B : Lapse.Data S Λ η) {ι : Type*} (U : ι → ChartPoint → ℝ)
    (p : Fin 3 × ι) := B.ds (U p.2) p.1

/-- The leaf square norms of an array and of its frame derivatives are at most a. -/
def LeafBound (B : Lapse.Data S Λ η) (ht : t ∈ Icc 0 S) {ι : Type*} [Fintype ι]
    (U : ι → ChartPoint → ℝ) (a : ℝ≥0∞) : Prop :=
  eLpNorm (fun x => len U (t,x)) 2 (volumeMeasure (B.leaf_riemannian ht)) ≤ a ∧
    eLpNorm (fun x => len (frameDerivative B U) (t,x)) 2
      (volumeMeasure (B.leaf_riemannian ht)) ≤ a

theorem LeafBound.mono {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ} {a b : ℝ≥0∞}
    (h : LeafBound B ht U a) (hab : a ≤ b) : LeafBound B ht U b := ⟨h.1.trans hab,h.2.trans hab⟩

theorem leaf_mono {ι κ : Type*} [Fintype ι] [Fintype κ] {U : ι → ChartPoint → ℝ}
    {W : κ → ChartPoint → ℝ} (h : ∀ x, len U (t,x) ≤ len W (t,x)) (μ : Measure ChartSpace) :
    eLpNorm (fun x => len U (t,x)) 2 μ ≤ eLpNorm (fun x => len W (t,x)) 2 μ :=
  eLpNorm_mono_real fun x => by
    rw [Real.norm_of_nonneg (Lapse.Framed.len_nonneg _ _)]
    exact h x

theorem second_derivative_len {z : ChartPoint} (hz : z ∈ Lapse.slab S) :
    len (frameDerivative B (secondEntries B)) z ≤ len (B.d B.spatial) z := by
  have h : (fun p => frameDerivative B (secondEntries B) p z) =
      fun p => -B.d B.spatial (p.1,(p.2.1,0,p.2.2.succ)) z :=
    funext fun p => B.ds_kk hz p.1 p.2.1 p.2.2
  rw [Lapse.Framed.len,h,Lapse.arrayNorm_neg]
  refine Lapse.arrayNorm_injective
    (φ := fun p : Fin 3 × Fin 3 × Fin 3 => (p.1,(p.2.1,(0 : Fin 4),p.2.2.succ))) ?_
    fun i => B.d B.spatial i z
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
  obtain rfl := h₁
  obtain rfl := h₂
  obtain rfl := Fin.succ_injective _ (Prod.mk.inj h₃).2
  rfl

theorem spatial_bound : LeafBound B ht B.spatial (ENNReal.ofReal η) :=
  ⟨B.connection_two ht,(B.leafNorm_eq ht (B.d B.spatial)).symm.trans_le
    (B.leaf_inputs ht).d_spatial⟩

theorem second_bound : LeafBound B ht (secondEntries B) (ENNReal.ofReal η) :=
  ⟨(leaf_mono (fun x => B.kk_len ⟨ht,mem_univ x⟩) _).trans (spatial_bound ht).1,
    (leaf_mono (fun x => second_derivative_len ⟨ht,mem_univ x⟩) _).trans (spatial_bound ht).2⟩

theorem lapse_bound (hη : η ≤ Lapse.provisionalThreshold Λ) :
    LeafBound B ht B.aa (ENNReal.ofReal ((1+Lapse.lapseFactor Λ)*η)) := by
  have h := mul_nonneg (Lapse.lapseFactor_pos B.one).le B.range.1
  constructor
  · have hl := (B.low_bounds hη ht).log 2 le_rfl
    rw [funext (B.log_len ht)] at hl
    exact hl.trans (ENNReal.ofReal_le_ofReal (by linarith [B.range.1]))
  · refine (leaf_mono (fun x => B.daa_len) _).trans ?_
    refine ((B.leafNorm_eq ht (B.d B.temporal)).symm.trans_le
      (B.leaf_inputs ht).d_temporal).trans (ENNReal.ofReal_le_ofReal (by linarith))

end Leaf

namespace Charts

variable (C : Charts B K) (v : ℝ) {s t : ℝ} (hs : s ∈ Ioc 0 S)

/-- The half norms of the entries of an array on a section, and its two area norms. -/
def sectionSize {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑ i, flatHalf (fun y : X => U i (C.faceIn v (t,y))) +
    eLpNorm (fun y => len U (C.faceIn v (t,y))) 2 ((C.plane v hs).area t) +
      eLpNorm (fun y => len U (C.faceIn v (t,y))) 4 ((C.plane v hs).area t)

theorem scalar_trace {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S))
    (ht : t ∈ Icc 0 s) :
    flatHalf (fun y : X => f (C.faceIn v (t,y))) +
      eLpNorm (fun y => f (C.faceIn v (t,y))) 2 ((C.plane v hs).area t) +
        eLpNorm (fun y => f (C.faceIn v (t,y))) 4 ((C.plane v hs).area t) ≤
      ENNReal.ofReal (traceCost K) *
        (eLpNorm (fun x => f (t,x)) 2 (volumeMeasure (B.leaf_riemannian ⟨ht.1,ht.2.trans hs.2⟩)) +
          eLpNorm (fun x => len (B.ds f) (t,x)) 2
            (volumeMeasure (B.leaf_riemannian ⟨ht.1,ht.2.trans hs.2⟩))) := by
  have ht' : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans hs.2⟩
  have hc : ContMDiff 𝓘(ℝ,ChartSpace) 𝓘(ℝ,ℝ) 1 (fun x => f (t,x)) :=
    ((Lapse.Framed.slice_smooth hf ht').of_le (by simp)).contMDiff
  obtain ⟨-,h₂,h₁,h₄⟩ := (C.leafChart ht').trace_bounds (EuclideanSpace.basisFun _ ℝ) hc v
  have hz : (C.leafChart ht').size (EuclideanSpace.basisFun _ ℝ) (fun x => f (t,x)) =
      eLpNorm (fun x => f (t,x)) 2 (volumeMeasure (B.leaf_riemannian ht')) +
        eLpNorm (fun x => len (B.ds f) (t,x)) 2 (volumeMeasure (B.leaf_riemannian ht')) := by
    refine congrArg₂ (· + ·) rfl ?_
    refine congrArg (fun g => eLpNorm g 2 (volumeMeasure (B.leaf_riemannian ht'))) ?_
    funext x
    exact (GlobalChart.differentialLength_eq (B.leaf_riemannian ht') _ x).trans
      (B.differential_len hf ht' x)
  rw [hz] at h₁ h₂ h₄
  rw [C.leaf_norm v hs ht] at h₂ h₄
  have hK : 0 ≤ K := zero_le_one.trans C.one_le
  have hS := Sobolev.S₃_pos.le
  refine (add_le_add (add_le_add h₁ h₂) h₄).trans ?_
  rw [← add_mul,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

theorem section_continuous {F : Type*} [TopologicalSpace F] {f : ChartPoint → F}
    (hf : ContinuousOn f (Lapse.slab S)) (ht : t ∈ Icc 0 S) :
    Continuous fun y : X => f (C.faceIn v (t,y)) := by
  have h : Continuous fun y : X => C.faceIn v (t,y) :=
    continuous_const.prodMk ((C.Φ t).continuous.comp (continuous_const.prodMk continuous_id))
  exact hf.comp_continuous h fun y => ⟨ht,mem_univ _⟩

theorem len_le_sum {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ) (z : ChartPoint) :
    len U z ≤ ∑ i, |U i z| := by
  classical
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => abs_nonneg _,?_⟩
  simp only [← sq_abs (U _ z)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

theorem abs_le_len {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ) (i : ι) (z : ChartPoint) :
    |U i z| ≤ len U z := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => U i z ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i))

theorem array_norm {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S)) (ht : t ∈ Icc 0 S) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ : Measure X) : eLpNorm (fun y => len U (C.faceIn v (t,y))) p μ ≤
      ∑ i, eLpNorm (fun y => U i (C.faceIn v (t,y))) p μ := by
  let f (i : ι) (y : X) : ℝ := |U i (C.faceIn v (t,y))|
  have hc (i : ι) : Continuous (f i) := (C.section_continuous v (hU i).continuousOn ht).abs
  have h₁ : eLpNorm (fun y => len U (C.faceIn v (t,y))) p μ ≤ eLpNorm (∑ i, f i) p μ := by
    refine eLpNorm_mono_real fun y => ?_
    rw [Real.norm_of_nonneg (Lapse.Framed.len_nonneg U _),Finset.sum_apply]
    exact len_le_sum U _
  have h₂ : eLpNorm (∑ i, f i) p μ ≤ ∑ i, eLpNorm (f i) p μ :=
    eLpNorm_sum_le (fun i _ => (hc i).aestronglyMeasurable) hp
  refine h₁.trans (h₂.trans (Finset.sum_le_sum fun i _ => ?_))
  exact (eLpNorm_norm fun y => U i (C.faceIn v (t,y))).le

/-- The trace bounds for a smooth array with leaf norm and derivative norm at most a. -/
theorem array_trace {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S)) (ht : t ∈ Icc 0 s) {a : ℝ≥0∞}
    (ha : LeafBound B ⟨ht.1,ht.2.trans hs.2⟩ U a) :
    C.sectionSize v hs U t ≤ Fintype.card ι * (ENNReal.ofReal (traceCost K) * (a+a)) := by
  have hb (i : ι) := C.scalar_trace v hs (hU i) ht
  have hi (i : ι) : eLpNorm (fun x => U i (t,x)) 2
      (volumeMeasure (B.leaf_riemannian ⟨ht.1,ht.2.trans hs.2⟩)) ≤ a :=
    (eLpNorm_mono_real fun x => abs_le_len U i (t,x)).trans ha.1
  have hd (i : ι) : eLpNorm (fun x => len (B.ds (U i)) (t,x)) 2
      (volumeMeasure (B.leaf_riemannian ⟨ht.1,ht.2.trans hs.2⟩)) ≤ a := by
    refine (eLpNorm_mono_real fun x => ?_).trans ha.2
    rw [Real.norm_of_nonneg (Lapse.Framed.len_nonneg _ _)]
    exact Lapse.arrayNorm_injective (φ := fun l : Fin 3 => (l,i))
      (fun _ _ h => (Prod.ext_iff.mp h).1) fun p => B.ds (U p.2) p.1 (t,x)
  have h₂ := C.array_norm v hU ⟨ht.1,ht.2.trans hs.2⟩ (p := 2) (by norm_num)
    ((C.plane v hs).area t)
  have h₄ := C.array_norm v hU ⟨ht.1,ht.2.trans hs.2⟩ (p := 4) (by norm_num)
    ((C.plane v hs).area t)
  refine (add_le_add (add_le_add le_rfl h₂) h₄).trans ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i _ => (hb i).trans
    (mul_le_mul_right (add_le_add (hi i) (hd i)) _)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Bulk norms on the face are bounded by the section norms, since `n ≤ 1` and `s ≤ 1`. -/
theorem bulk_le {f : ChartPoint → ℝ} (hf : ContinuousOn f (Lapse.slab S)) {p a : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (h : ∀ t ∈ Icc 0 s,
      eLpNorm (fun y => f (C.faceIn v (t,y))) p ((C.plane v hs).area t) ≤ a) :
    eLpNorm (fun z => f (C.faceIn v z)) p (C.plane v hs).ν ≤ a := by
  refine (eLpNorm_mono_measure _ (C.ν_le v hs)).trans ?_
  have hf' : ContinuousOn f (Icc 0 s ×ˢ univ) := hf.mono fun z hz =>
    ⟨⟨hz.1.1,hz.1.2.trans hs.2⟩,mem_univ _⟩
  rw [← C.sheet_norm v hs hf,(C.chartFamily hs).sheet_norm v hf' hp₀ hp]
  have hb : ∀ᵐ t ∂volume.restrict (Icc 0 s),
      ‖eLpNorm (fun x => f (t,x)) p ((C.chartFamily hs).area v t)‖ₑ ≤ a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [C.family_norm v hs ht]
    exact h t ht
  refine (eLpNorm_le_of_ae_enorm_bound hb).trans ?_
  rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,smul_eq_mul]
  have h₁ : ENNReal.ofReal s ≤ 1 := ENNReal.ofReal_le_one.mpr (hs.2.trans B.time.2)
  exact mul_le_of_le_one_right' (ENNReal.rpow_le_one h₁ (by positivity))

/-! ## The estimate -/

/-- The constant of the section and bulk bounds. -/
def entryFactor (K Λ : ℝ) : ℝ := 192 * (traceCost K * (1+Lapse.lapseFactor Λ))

theorem traceCost_pos (hK : 1 ≤ K) : 0 < traceCost K := by
  have h := zero_lt_one.trans_le hK
  have hS := Sobolev.S₃_pos
  unfold traceCost
  positivity

theorem entryFactor_pos (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : 0 < entryFactor K Λ :=
  mul_pos (by norm_num) (mul_pos (traceCost_pos hK)
    (add_pos zero_lt_one (Lapse.lapseFactor_pos hΛ)))

/-- The section bound for an array with at most 48 entries. -/
theorem section_bound {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S)) (hι : Fintype.card ι ≤ 48)
    (ht : t ∈ Icc 0 s)
    (ha : LeafBound B ⟨ht.1,ht.2.trans hs.2⟩ U (ENNReal.ofReal ((1+Lapse.lapseFactor Λ)*η))) :
    C.sectionSize v hs U t ≤ ENNReal.ofReal (entryFactor K Λ / 2 * η) := by
  have hT := (traceCost_pos C.one_le).le
  have hb : 0 ≤ (1+Lapse.lapseFactor Λ)*η :=
    mul_nonneg (add_nonneg zero_le_one (Lapse.lapseFactor_pos B.one).le) B.range.1
  refine (C.array_trace v hs hU ht ha).trans ?_
  have hc : (Fintype.card ι : ℝ≥0∞) ≤ ENNReal.ofReal 48 := by
    rw [ENNReal.ofReal_ofNat]
    exact_mod_cast hι
  rw [← ENNReal.ofReal_add hb hb,← ENNReal.ofReal_mul hT]
  refine (mul_le_mul_left hc _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [entryFactor]
  ring

/-- The two bulk norms of an array on the face. -/
def bulkSize {ι : Type*} [Fintype ι] (U : ι → ChartPoint → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun z => len U (C.faceIn v z)) 2 (C.plane v hs).ν +
    eLpNorm (fun z => len U (C.faceIn v z)) 4 (C.plane v hs).ν

theorem bulk_bound {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S)) (hι : Fintype.card ι ≤ 48)
    (ha : ∀ t (ht : t ∈ Icc 0 S),
      LeafBound B ht U (ENNReal.ofReal ((1+Lapse.lapseFactor Λ)*η))) :
    C.bulkSize v hs U ≤ ENNReal.ofReal (entryFactor K Λ * η) := by
  have hc : ContinuousOn (len U) (Lapse.slab S) :=
    (continuousOn_finsetSum _ fun i _ => (hU i).continuousOn.pow 2).sqrt
  have hb (t : ℝ) (ht : t ∈ Icc 0 s) := C.section_bound v hs hU hι ht (ha t _)
  have hC : 0 ≤ entryFactor K Λ / 2 * η :=
    mul_nonneg (div_nonneg (entryFactor_pos C.one_le B.one).le zero_le_two) B.range.1
  refine (add_le_add
    (C.bulk_le v hs hc (by simp) (by simp) fun t ht =>
      (le_add_self.trans le_self_add).trans (hb t ht))
    (C.bulk_le v hs hc (by simp) (by simp) fun t ht => le_add_self.trans (hb t ht))).trans ?_
  rw [← ENNReal.ofReal_add hC hC]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem section_bounds (ht : t ∈ Icc 0 s) :
    C.sectionSize v hs (secondEntries B) t ≤ ENNReal.ofReal (entryFactor K Λ * η) ∧
      C.sectionSize v hs B.aa t ≤ ENNReal.ofReal (entryFactor K Λ * η) ∧
        C.sectionSize v hs B.spatial t ≤ ENNReal.ofReal (entryFactor K Λ * η) := by
  have h₁ := (Lapse.lapseFactor_pos B.one).le
  have hη : ENNReal.ofReal η ≤ ENNReal.ofReal ((1+Lapse.lapseFactor Λ)*η) :=
    ENNReal.ofReal_le_ofReal (by nlinarith [B.range.1,mul_nonneg h₁ B.range.1])
  have he : ENNReal.ofReal (entryFactor K Λ / 2 * η) ≤ ENNReal.ofReal (entryFactor K Λ * η) :=
    ENNReal.ofReal_le_ofReal (by
      have := mul_nonneg (entryFactor_pos C.one_le B.one).le B.range.1
      linarith)
  have ht' : t ∈ Icc 0 S := ⟨ht.1,ht.2.trans hs.2⟩
  have hk := C.section_bound v hs (U := secondEntries B) (fun p => B.kk_smooth p.1 p.2)
    (by simp) ht ((second_bound ht').mono ht' hη)
  have ha := C.section_bound v hs (U := B.aa) B.aa_smooth (by simp) ht (lapse_bound ht' C.small)
  have hA := C.section_bound v hs (U := B.spatial) B.spatial_smooth (by simp) ht
    ((spatial_bound ht').mono ht' hη)
  exact ⟨hk.trans he,ha.trans he,hA.trans he⟩

theorem bulk_bounds :
    C.bulkSize v hs (secondEntries B) ≤ ENNReal.ofReal (entryFactor K Λ * η) ∧
      C.bulkSize v hs B.aa ≤ ENNReal.ofReal (entryFactor K Λ * η) := by
  have h₁ := (Lapse.lapseFactor_pos B.one).le
  have hη : ENNReal.ofReal η ≤ ENNReal.ofReal ((1+Lapse.lapseFactor Λ)*η) :=
    ENNReal.ofReal_le_ofReal (by nlinarith [B.range.1,mul_nonneg h₁ B.range.1])
  exact ⟨C.bulk_bound v hs (fun p => B.kk_smooth p.1 p.2) (by simp) fun t ht =>
      (second_bound ht).mono ht hη,
    C.bulk_bound v hs B.aa_smooth (by simp) fun t ht => lapse_bound ht C.small⟩

end Charts

/-- The section and bulk bounds for the adapted entries of k, `d log n` and A on a fixed face. -/
theorem entry_cap (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      (∀ t ∈ Icc 0 s,
        C.sectionSize v F.time (secondEntries B) t ≤ ENNReal.ofReal (c*η) ∧
          C.sectionSize v F.time B.aa t ≤ ENNReal.ofReal (c*η) ∧
            C.sectionSize v F.time B.spatial t ≤ ENNReal.ofReal (c*η)) ∧
      C.bulkSize v F.time (secondEntries B) ≤ ENNReal.ofReal (c*η) ∧
        C.bulkSize v F.time B.aa ≤ ENNReal.ofReal (c*η) :=
  ⟨Charts.entryFactor K Λ,Charts.entryFactor_pos hK hΛ,fun _ _ _ C v _ _ F =>
    ⟨fun _ ht => C.section_bounds v F.time ht,C.bulk_bounds v F.time⟩⟩

end Curvature.Optical.FixedFace
