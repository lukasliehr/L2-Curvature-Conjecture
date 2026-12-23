import Curvature.Aggregation.PrefixData.Basic

/-!
# Optical fields and measures of the prefix input

The rest of fields (1) and (2) of `st:zp-s147:prefix-data`. All of them are read off the normal
record. The faces carry `dt dA_t` for the own norms and `n dt dA_t` for the flux, and the slab
carries `dV₀ = dt dμ_t` and `dV = n dt dμ_t`. On a singleton these measures vanish and the open
test domain is empty, while the cap values remain.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Extension.Classical (matrixField)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical (PhaseSlab.face PhaseSlab.flatVolume PhaseSlab.lintegral_face
  PhaseSlab.lintegral_flatVolume PhaseSlab.lintegral_slabVolume PhaseSlab.sectionArea
  PhaseSlab.slabVolume PhaseSlab.sliceVolume)
open Optical.NormalData (Event Sign)
open Strategy (ReferenceLabel)
open Strategy.Provisional
open Strategy.Selected (joined signed)

/-! ### Measures on a prefix -/

section Measures
variable {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c r : ℝ)

/-- The measure `dt dA_t` of the own face `{v_σ = c}` over `[0,r]`. The flux uses `faceMeasure`,
which has the density n with respect to it. -/
def ownFace : Measure Event := (PhaseSlab.face (T.phase σ) (-c) θ).restrict (Icc 0 r ×ˢ univ)

/-- The measure `dV₀ = dt dμ_t` over `[0,r]`. -/
def prefixFlat : Measure Event := (PhaseSlab.flatVolume T.slab).restrict (Icc 0 r ×ˢ univ)

/-- The spacetime volume `dV = n dt dμ_t` over `[0,r]`. -/
def prefixVolume : Measure Event := (PhaseSlab.slabVolume T.slab).restrict (Icc 0 r ×ˢ univ)

theorem faceMeasure_own : faceMeasure T σ θ c r =
    (ownFace T σ θ c r).withDensity fun p => ENNReal.ofReal (T.slab.n p) := rfl

variable {T σ θ c r}

/-- Restriction of an iterated integral over `[0,S]` to a shorter prefix. -/
private theorem lintegral_prefix {μ : Measure Event} {ν : ℝ → Measure Space} {w : Event → ℝ≥0∞}
    (h : ∀ f : Event → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂μ = ∫⁻ t in Icc 0 S, ∫⁻ x, w (t,x) * f (t,x) ∂ν t)
    (hr : r ≤ S) {f : Event → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in Icc 0 r ×ˢ univ, f p ∂μ = ∫⁻ t in Icc 0 r, ∫⁻ x, w (t,x) * f (t,x) ∂ν t := by
  have hB : MeasurableSet (Icc 0 r ×ˢ (univ : Set Space)) := measurableSet_Icc.prod .univ
  have he (t : ℝ) : ∫⁻ x, w (t,x) * (Icc 0 r ×ˢ (univ : Set Space)).indicator f (t,x) ∂ν t =
      (Icc 0 r).indicator (fun t => ∫⁻ x, w (t,x) * f (t,x) ∂ν t) t := by
    by_cases ht : t ∈ Icc 0 r
    · rw [indicator_of_mem ht]
      exact lintegral_congr fun x => congrArg (w (t,x) * ·)
        (indicator_of_mem (show (t,x) ∈ Icc 0 r ×ˢ univ from ⟨ht,mem_univ _⟩) f)
    · rw [indicator_of_notMem ht]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      rw [indicator_of_notMem fun h => ht h.1,mul_zero]
  rw [← lintegral_indicator hB,h _ (hf.indicator hB)]
  simp only [he]
  rw [lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right hr)]

/-- The four measures integrate Borel functions first over the sections or slices, with `dA_t` or
`dμ_t`, and then in time. The flux measure and the volume contain the lapse. -/
theorem lintegral_measures (hr : r ≤ S) {f : Event → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂ownFace T σ θ c r = ∫⁻ t in Icc 0 r, ∫⁻ x, f (t,x) ∂faceArea T σ θ c t ∧
    ∫⁻ p, f p ∂faceMeasure T σ θ c r =
      ∫⁻ t in Icc 0 r, ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) * f (t,x) ∂faceArea T σ θ c t ∧
    ∫⁻ p, f p ∂prefixFlat T r =
      ∫⁻ t in Icc 0 r, ∫⁻ x, f (t,x) ∂PhaseSlab.sliceVolume T.slab t ∧
    ∫⁻ p, f p ∂prefixVolume T r = ∫⁻ t in Icc 0 r,
      ∫⁻ x, ENNReal.ofReal (T.slab.n (t,x)) * f (t,x) ∂PhaseSlab.sliceVolume T.slab t := by
  refine ⟨?_,lintegral_faceMeasure T σ θ c hr hf,?_,?_⟩
  · have h := lintegral_prefix (μ := PhaseSlab.face (T.phase σ) (-c) θ)
      (ν := fun t => faceArea T σ θ c t) (w := fun _ => 1) (fun f hf => by
        simp only [one_mul]
        exact PhaseSlab.lintegral_face (T.phase σ) hf (-c) θ) hr hf
    simp only [one_mul] at h
    exact h
  · have h := lintegral_prefix (μ := PhaseSlab.flatVolume T.slab)
      (ν := fun t => PhaseSlab.sliceVolume T.slab t) (w := fun _ => 1) (fun f hf => by
        simp only [one_mul]
        exact PhaseSlab.lintegral_flatVolume T.slab hf) hr hf
    simp only [one_mul] at h
    exact h
  · exact lintegral_prefix (μ := PhaseSlab.slabVolume T.slab)
      (ν := fun t => PhaseSlab.sliceVolume T.slab t)
      (w := fun p => ENNReal.ofReal (T.slab.n p))
      (fun f hf => PhaseSlab.lintegral_slabVolume T.slab hf) hr hf

variable (T σ θ c) in
/-- On the singleton `[0,0]` all integrated norms vanish and the open test domain is empty. -/
theorem measures_singleton : ownFace T σ θ c 0 = 0 ∧ faceMeasure T σ θ c 0 = 0 ∧
    prefixFlat T 0 = 0 ∧ prefixVolume T 0 = 0 ∧ Ioo (0:ℝ) 0 = ∅ := by
  have h {μ : Measure Event} {g : ℝ → ℝ≥0∞}
      (hμ : ∫⁻ _, 1 ∂μ = ∫⁻ t in Icc (0:ℝ) 0, g t) : μ = 0 := by
    refine Measure.measure_univ_eq_zero.mp ?_
    rw [← lintegral_one,hμ,Icc_self,Measure.restrict_singleton]
    simp
  have H := lintegral_measures (T := T) (σ := σ) (θ := θ) (c := c) T.pos.le
    (measurable_const (a := (1:ℝ≥0∞)))
  exact ⟨h H.1,faceMeasure_zero T σ θ c,h H.2.2.1,h H.2.2.2,Ioo_self 0⟩

end Measures

namespace Base

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- The cap of field (1). In `x = X/4` the pair of the slab is `(g_CE(4x),4s k_CE(4x))`. The input
for each sign has the same domain, annulus metric and size, and its second form is multiplied by
the sign. All extension and strip witnesses are part of the choices, hence common to both signs. -/
theorem cap (x : Space) :
    X.record.datum.framed.g (0,x) =
      RicciCoordinates.form (matrixField (joined X.record.datum.D).g ((4:ℝ) • x)) ∧
    (∀ v w, X.record.datum.framed.product.k (0,x) v w =
      RicciCoordinates.form ((4 * X.record.datum.s.val) •
        matrixField (joined X.record.datum.D).k ((4:ℝ) • x)) v w) ∧
    ∀ s : Sign, (signed X.record.datum.D s).d.domain = X.record.datum.D.d.domain ∧
      (signed X.record.datum.D s).d.g = X.record.datum.D.d.g ∧
      (signed X.record.datum.D s).d.k = s.val • X.record.datum.D.d.k ∧
      (signed X.record.datum.D s).d.η = X.record.datum.D.d.η :=
  ⟨(X.record.cap_pair x).1,(X.record.cap_pair x).2,fun s =>
    have h := Strategy.Selected.signed_input X.record.datum.D s
    ⟨h.1,h.2.1,h.2.2,Strategy.Selected.signed_size X.record.datum.D s⟩⟩

/-- Field (2) for the slab. The pair is the physical alternative. On every positive prefix the
seven tried quantities satisfy their bounds, and the outputs (B9) and (B10) are defined by the real
scalar gradient tests of `st:low-reference:bootstrap`(3). The curvature array in `(T,∂₁,∂₂,∂₃)` is
a continuous path in the real space `H¹(dx)`. -/
theorem fields : X.record.datum.R.pair = .physical p X.record.datum.input ∧
    (∀ {s : ℝ} (h₀ : 0 < s) (hs : s ≤ X.S),
      (∀ j ∈ ReferenceLabel.trial, X.record.datum.R.Φ h₀ hs j ≤
        ENNReal.ofReal (ReferenceLabel.bound μ.M ε j)) ∧
      X.record.datum.R.Φ h₀ hs (some .b9) ^ 2 = ∫⁻ r in Ioo 0 s,
        X.record.datum.R.S.dualAt X.record.datum.R.S.nullA r ^ 2 ∧
      X.record.datum.R.Φ h₀ hs (some .b10) ^ 2 = ∫⁻ r in Ioo 0 s,
        X.record.datum.R.S.dualAt X.record.datum.R.S.crossA r ^ 2) ∧
    CurvaturePath X.record.datum.framed :=
  ⟨X.record.datum.pair,fun h₀ hs => ⟨X.record.bootstrap h₀ hs,
    X.record.datum.R.dual_sq h₀ hs⟩,X.record.datum.curvature_path⟩

/-- The lapse, the metric and the frame have one-sided traces on every prefix of positive length.
The values at its two ends are the limits from the open interval. -/
theorem traces {r t : ℝ} (hr : r ≤ X.S) (ht : t ∈ Icc 0 r) (x : Space) :
    Tendsto (fun s => (X.record.datum.framed.n (s,x),X.record.datum.framed.g (s,x),
      fun i => X.record.datum.framed.e i (s,x))) (𝓝[Ioo 0 r] t)
      (𝓝 (X.record.datum.framed.n (t,x),X.record.datum.framed.g (t,x),
        fun i => X.record.datum.framed.e i (t,x))) := by
  have hz : ((t,x) : Event) ∈ Optical.Lapse.slab X.S := ⟨⟨ht.1,ht.2.trans hr⟩,mem_univ _⟩
  have hs : Tendsto (fun s : ℝ => ((s,x) : Event)) (𝓝[Ioo 0 r] t)
      (𝓝[Optical.Lapse.slab X.S] (t,x)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_id.prodMk continuous_const).tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs => ⟨⟨hs.1.le,hs.2.le.trans hr⟩,mem_univ _⟩⟩
  exact ((X.record.datum.framed.smooth_n.smoothOn _ hz).continuousWithinAt.tendsto.comp
    hs).prodMk_nhds (((X.record.datum.framed.smooth_g.smoothOn _ hz).continuousWithinAt.tendsto.comp
      hs).prodMk_nhds (tendsto_pi_nhds.mpr fun i =>
        (X.record.datum.framed.smooth_e i |>.smoothOn _ hz).continuousWithinAt.tendsto.comp hs))

/-- The exterior record of field (1). The exterior datum holds at `2e^{2d_*}`. The path `1-n` is
`C¹` in the sum of the `L⁶(dx)` norm and the gradient norm. At the size `m` the normal labels have
an exterior prefix with one nonnegative sequence, and the square sums of its enlarged envelope are
at most `(K_e m)²`. -/
theorem exterior :
    Nonempty (ExteriorData C.low.choices.toPreparation X.record.datum.input
      X.record.datum.threshold (2 * Real.exp (2 * μ.d)) X.T) ∧
    X.record.datum.framed.EnergyPath ∧
    ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧
      Exterior.Prefix (Optical.Lapse.prefixParameters A) X.record.q.m
        (X.record.datum.framed.product.cartesian e) ∧
      ∀ N, ∑ j ∈ Finset.range N, Exterior.enlargedEnvelope X.record.q.m e j ^ 2 ≤
        (C.low.exterior.K * X.record.q.m) ^ 2 := by
  obtain ⟨w,hw,h,-⟩ := X.record.outputs.path
  obtain ⟨e,he,hp,hN,-⟩ := X.record.outputs.exterior
  exact ⟨⟨X.record.exteriorData⟩,⟨w,hw,h⟩,e,he,hp,hN⟩

end Base

end Curvature.Aggregation.PrefixData
