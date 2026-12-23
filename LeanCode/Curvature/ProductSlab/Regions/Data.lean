import Curvature.ProductSlab.Normal.Product
import Curvature.TransportCap.Face

/-!
# Optical and whole regions of a normal product

Definition `st:fm158-1:region-data`. A region over `[r,s]` is the whole slab `[r,s] × Σ`, or the
sublevel `{w ≤ c}` of a smooth function with `Tw = |∇w| > 0`. The face measure of the level
`H = {w = c}` is `n dt dA_t` over the open time interval, with the induced areas `dA_t` of the
sections. It is carried by H and gives zero to the caps. There is no face for a whole region.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab.NormalProduct

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (lapseExt lapseExt_measurable smooth_continuousOn space)
open Optical.Slab (SmoothParam)
open TransportCap (Regular area)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] (P : NormalProduct E M) {p : ℝ × M} {t c : ℝ}

variable {P} in
/-- A function with local smooth extensions across the caps is smooth in the charts of the slab. -/
theorem smooth_of_param {w : ℝ × M → ℝ} (hw : SmoothParam E (Icc 0 P.S) w) :
    SmoothFunction (Time.Domain.closedInterval P.pos) E w := by
  rintro χ hχ ⟨t,y⟩ ⟨⟨ht,-⟩,-,hy⟩
  have h := (hw χ hχ t ht _ (χ.map_target hy)).regular ⟨ht,mem_univ _⟩
  rw [χ.right_inv hy] at h
  exact h.mono inter_subset_left

/-- The lapse is continuous on the product, the caps included. -/
theorem lapse_continuousOn : ContinuousOn P.slab.n P.carrier :=
  smooth_continuousOn (smooth_of_param P.slab.smooth_n)

/-- A smooth real function `w` on the product with `Tw = |∇w| > 0`. It has local smooth extensions
at the two caps. -/
structure OpticalFunction where
  w : ℝ × M → ℝ
  smooth : SmoothParam E (Icc 0 P.S) w
  equation : ∀ p ∈ P.carrier, P.slab.rate p w = P.slab.length p (P.slab.grad p w)
  positive : ∀ p ∈ P.carrier, 0 < P.slab.length p (P.slab.grad p w)

/-- The data of a region over `[r,s]`. It is a whole region if there is no level, and otherwise the
optical region of the function w and the number c. -/
structure Region where
  r : ℝ
  s : ℝ
  nonneg : 0 ≤ r
  lt : r < s
  le : s ≤ P.S
  level : Option (P.OpticalFunction × ℝ)

variable {P}

namespace OpticalFunction

variable (Q : P.OpticalFunction)

theorem smoothFunction : SmoothFunction (Time.Domain.closedInterval P.pos) E Q.w :=
  smooth_of_param Q.smooth

/-- The function w is regular on every slice. -/
theorem regular : Regular P.slab Q.w where
  smooth := Q.smoothFunction
  gradient p hp h0 := by
    have h := Q.positive p ⟨hp,mem_univ _⟩
    rw [h0] at h
    exact h.ne' ((congrArg Real.sqrt (map_zero (P.slab.h p.1 p.2 0))).trans Real.sqrt_zero)

theorem continuousOn : ContinuousOn Q.w P.carrier := smooth_continuousOn Q.smoothFunction

/-- The generator `ℓ = T - ∇w/|∇w|`. -/
def generator (p : ℝ × M) : ℝ × E :=
  P.slab.T p - (0,(P.slab.length p (P.slab.grad p Q.w))⁻¹ • P.slab.grad p Q.w)

/-- The optical region `{r ≤ t ≤ s, w ≤ c}`. -/
def region (c : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ P.S) : P.Region :=
  ⟨r,s,hr,hrs,hs,some (Q,c)⟩

section Area

variable [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian area `dA_t` of the section `{w = c} ∩ Σ_t`, a Borel measure on Σ. -/
def sectionArea (c t : ℝ) : Measure M := area P.slab Q.w t c

theorem lintegral_sectionArea (ht : t ∈ Icc 0 P.S) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Q.sectionArea c t =
      ∫⁻ x : Coarea.RegularLevel.level univ (fun x => Q.w (t,x)) c, f x.val
        ∂(Q.regular.level ht).area c :=
  TransportCap.lintegral_area Q.regular ht hf

/-- The area is zero for an empty section. -/
theorem sectionArea_empty (h : {x | Q.w (t,x) = c} = ∅) : Q.sectionArea c t = 0 :=
  TransportCap.area_empty Q.regular h

variable [MeasurableSpace E] [BorelSpace E]

/-- The measure `n dt dA_t` on the level `{w = c}` over the open interval `(r,s)`. -/
def faceMeasure (c r s : ℝ) : Measure (ℝ × M) :=
  ((TransportCap.face P.slab Q.w c).withDensity (lapseExt P.slab)).restrict (Ioo r s ×ˢ univ)

/-- Iterated integration for the face measure. -/
theorem lintegral_faceMeasure {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ P.S) {f : ℝ × M → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ p, f p ∂Q.faceMeasure c r s =
      ∫⁻ t in Ioo r s, ∫⁻ x, f (t,x) * ENNReal.ofReal (P.slab.n (t,x)) ∂Q.sectionArea c t := by
  have hU : MeasurableSet (Ioo r s ×ˢ (univ : Set M)) := measurableSet_Ioo.prod .univ
  have hI : Ioo r s ⊆ Icc 0 P.S := Ioo_subset_Icc_self.trans (Icc_subset_Icc hr hs)
  rw [faceMeasure,← lintegral_indicator hU,
    lintegral_withDensity_eq_lintegral_mul _ (lapseExt_measurable _) (hf.indicator hU)]
  refine (TransportCap.lintegral_face Q.regular ((lapseExt_measurable P.slab).mul
    (hf.indicator hU)) c).trans ?_
  have he (t : ℝ) (ht : t ∈ Icc 0 P.S) :
      ∫⁻ x, (lapseExt P.slab * (Ioo r s ×ˢ univ).indicator f) (t,x) ∂area P.slab Q.w t c =
        (Ioo r s).indicator (fun t => ∫⁻ x, f (t,x) * ENNReal.ofReal (P.slab.n (t,x))
          ∂Q.sectionArea c t) t := by
    by_cases h : t ∈ Ioo r s
    · rw [indicator_of_mem h]
      refine lintegral_congr fun x => ?_
      have hx : (t,x) ∈ space (Time.Domain.closedInterval P.pos) M := ⟨ht,mem_univ _⟩
      rw [Pi.mul_apply,indicator_of_mem (show (t,x) ∈ Ioo r s ×ˢ (univ : Set M) from
        ⟨h,mem_univ _⟩),lapseExt,indicator_of_mem hx,mul_comm]
    · rw [indicator_of_notMem h]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      rw [Pi.mul_apply,indicator_of_notMem fun hx : (t,x) ∈ Ioo r s ×ˢ (univ : Set M) => h hx.1,
        mul_zero]
  refine (setLIntegral_congr_fun measurableSet_Icc fun t ht => he t ht).trans ?_
  rw [setLIntegral_indicator measurableSet_Ioo,inter_eq_left.mpr hI]

end Area

end OpticalFunction

namespace Region

variable (R : P.Region)

/-- The cap `A_τ`, which is `{w ≤ c} ∩ Σ_τ`, and the full slice for a whole region. -/
def cap (τ : ℝ) : Set M :=
  match R.level with
  | none => univ
  | some q => {x | q.1.w (τ,x) ≤ q.2}

/-- The section `P_τ = {w = c} ∩ Σ_τ`, empty for a whole region. -/
def edge (τ : ℝ) : Set M :=
  match R.level with
  | none => ∅
  | some q => {x | q.1.w (τ,x) = q.2}

/-- The region `Ω`. -/
def domain : Set (ℝ × M) := {p | p.1 ∈ Icc R.r R.s ∧ p.2 ∈ R.cap p.1}

/-- The lateral face `H`, empty for a whole region. -/
def face : Set (ℝ × M) := {p | p.1 ∈ Icc R.r R.s ∧ p.2 ∈ R.edge p.1}

/-- The generator `ℓ = T - ∇w/|∇w|` of the face. It is not used for a whole region. -/
def generator (p : ℝ × M) : ℝ × E :=
  match R.level with
  | none => 0
  | some q => q.1.generator p

theorem interval_subset : Icc R.r R.s ⊆ Icc 0 P.S := Icc_subset_Icc R.nonneg R.le

/-- A whole region has full caps, the domain `[r,s] × Σ` and no face. -/
theorem whole (h : R.level = none) : (∀ τ, R.cap τ = univ) ∧ R.domain = Icc R.r R.s ×ˢ univ ∧
    (∀ τ, R.edge τ = ∅) ∧ R.face = ∅ := by
  have h₁ (τ : ℝ) : R.cap τ = univ := by rw [cap,h]
  have h₂ (τ : ℝ) : R.edge τ = ∅ := by rw [edge,h]
  refine ⟨h₁,Set.ext fun p => ?_,h₂,Set.ext fun p => ?_⟩
  · simp only [domain,h₁,mem_setOf_eq,mem_univ,mem_prod]
  · simp only [face,h₂,mem_setOf_eq,mem_empty_iff_false,and_false]

/-- The region and its face are closed. -/
theorem closed : IsClosed R.domain ∧ IsClosed R.face := by
  have hI : IsClosed (Icc R.r R.s ×ˢ (univ : Set M)) := isClosed_Icc.prod isClosed_univ
  rcases h : R.level with _ | ⟨Q,c⟩
  · obtain ⟨-,h₁,-,h₂⟩ := R.whole h
    rw [h₁,h₂]
    exact ⟨hI,isClosed_empty⟩
  · have hw := Q.continuousOn.mono (prod_mono_left (t := univ) R.interval_subset)
    have h₁ : R.domain = (Icc R.r R.s ×ˢ univ) ∩ Q.w ⁻¹' Iic c := Set.ext fun p => by
      simp only [domain,cap,h,mem_setOf_eq,mem_inter_iff,mem_prod,mem_univ,and_true,mem_preimage,
        mem_Iic]
    have h₂ : R.face = (Icc R.r R.s ×ˢ univ) ∩ Q.w ⁻¹' {c} := Set.ext fun p => by
      simp only [face,edge,h,mem_setOf_eq,mem_inter_iff,mem_prod,mem_univ,and_true,mem_preimage,
        mem_singleton_iff]
    rw [h₁,h₂]
    exact ⟨hw.preimage_isClosed_of_isClosed hI isClosed_Iic,
      hw.preimage_isClosed_of_isClosed hI isClosed_singleton⟩

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The face measure `dμ_H = n dt dA_t` over the open time interval, zero for a whole region. -/
def faceMeasure : Measure (ℝ × M) :=
  match R.level with
  | none => 0
  | some q => q.1.faceMeasure q.2 R.r R.s

/-- There is no face measure on a whole region. -/
theorem faceMeasure_whole (h : R.level = none) : R.faceMeasure = 0 := by rw [faceMeasure,h]

variable {Q : P.OpticalFunction}

theorem faceMeasure_optical (h : R.level = some (Q,c)) :
    R.faceMeasure = Q.faceMeasure c R.r R.s := by rw [faceMeasure,h]

/-- The face measure of an optical region, `μ_H(B) = ∫_{(r,s)} ∫_{P_t} 1_B n dA_t dt`. -/
theorem faceMeasure_apply (h : R.level = some (Q,c)) {B : Set (ℝ × M)} (hB : MeasurableSet B) :
    R.faceMeasure B = ∫⁻ t in Ioo R.r R.s, ∫⁻ x,
      B.indicator (fun p => ENNReal.ofReal (P.slab.n p)) (t,x) ∂Q.sectionArea c t := by
  rw [R.faceMeasure_optical h,← lintegral_indicator_one hB,
    Q.lintegral_faceMeasure R.nonneg R.le (measurable_one.indicator hB)]
  refine lintegral_congr fun t => lintegral_congr fun x => ?_
  by_cases hx : (t,x) ∈ B
  · rw [indicator_of_mem hx,indicator_of_mem hx,Pi.one_apply,one_mul]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]

/-- The face measure is carried by the open part `H ∩ {r < t < s}` of the face. In particular it
is a measure on H which gives zero to the two cap sections. -/
theorem faceMeasure_carrier : ∀ᵐ p ∂R.faceMeasure, p ∈ R.face ∧ p.1 ∈ Ioo R.r R.s := by
  rcases h : R.level with _ | ⟨Q,c⟩
  · rw [R.faceMeasure_whole h]
    exact ae_zero.symm ▸ Filter.eventually_bot
  · rw [R.faceMeasure_optical h,OpticalFunction.faceMeasure]
    have h₁ := ae_restrict_mem (μ := (TransportCap.face P.slab Q.w c).withDensity
      (lapseExt P.slab)) (measurableSet_Ioo.prod (MeasurableSet.univ (α := M)) :
        MeasurableSet (Ioo R.r R.s ×ˢ (univ : Set M)))
    have h₂ := ae_restrict_of_ae (s := Ioo R.r R.s ×ˢ (univ : Set M))
      ((withDensity_absolutelyContinuous _ (lapseExt P.slab)).ae_le
        (TransportCap.face_ae Q.regular c))
    filter_upwards [h₁,h₂] with p hp hq
    refine ⟨⟨Ioo_subset_Icc_self hp.1,?_⟩,hp.1⟩
    rw [edge,h]
    exact hq.2

theorem faceMeasure_compl : R.faceMeasure R.faceᶜ = 0 := by
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [R.faceMeasure_carrier] with p hp hq
  exact hq hp.1

/-- The two cap sections have measure zero. -/
theorem faceMeasure_caps : R.faceMeasure ({R.r,R.s} ×ˢ univ) = 0 := by
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [R.faceMeasure_carrier] with p hp hq
  rcases hq.1 with h | h
  · exact hp.2.1.ne' h
  · exact hp.2.2.ne h

/-- The measure of an empty face is zero, so that every integral over it vanishes. -/
theorem faceMeasure_empty (h : R.face = ∅) : R.faceMeasure = 0 := by
  have h₁ := R.faceMeasure_compl
  rwa [h,compl_empty,Measure.measure_univ_eq_zero] at h₁

end Region

end Curvature.ProductSlab.NormalProduct
