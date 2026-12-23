import Curvature.Aggregation.TensorCoarea.Slab

/-!
# The coarea bound at a fixed angle

Lemma `st:fm136-5:tensor-coarea`. For a nonnegative function `f` and a function `ψ` of the level,
the coarea formula gives the integral of `f ψ(u_ω)` over a slice and over the slab as the integral
of `ψ` against the integrals of `b_ω f` over the sections and the faces. The constants are the
supremum of the coarea factor times the density of the measure and the supremum of the section or
face integrals.
-/

open Filter Set Module Manifold IsManifold MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.TensorCoarea.LevelSlab

open Angular (Sphere)
open Coarea (RegularLevel)

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (D : LevelSlab K X M) {t : ℝ} {θ : Sphere}

open Classical in
/-- The induced area `dA_t` on the section `P_{t,v,ω} = {u_ω(t,·) = v}` as a measure on the slice,
zero at times outside the slab. -/
def area (t v : ℝ) (θ : Sphere) : Measure M :=
  if ht : t ∈ K then ((D.level θ t ht).area v).map Subtype.val else 0

theorem area_eq (ht : t ∈ K) (v : ℝ) (θ : Sphere) :
    D.area t v θ = ((D.level θ t ht).area v).map Subtype.val := dif_pos ht

/-- The measure `b_ω dA_t` on the sections. -/
def weighted (θ : Sphere) (q : ℝ × ℝ) : Measure M := levelMeasure (D.level θ) q

theorem lintegral_weighted (ht : t ∈ K) (v : ℝ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂D.weighted θ (t,v) =
      ∫⁻ x, f x * ENNReal.ofReal (D.b (t,x) θ) ∂D.area t v θ := by
  have h1 : Measurable fun x => f x * ENNReal.ofReal (D.b (t,x) θ) :=
    hf.mul (D.b_measurable ht θ).ennreal_ofReal
  rw [weighted,levelMeasure_eq (D.level θ) ht,(D.level θ t ht).lintegral_slice v hf,
    D.area_eq ht,lintegral_map h1 measurable_subtype_coe]
  rfl

/-- A function of the level is constant on the sections. -/
theorem weighted_level (ht : t ∈ K) (v : ℝ) {f : M → ℝ≥0∞} (hf : Measurable f) {ψ : ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) : ∫⁻ x, f x * ψ (D.u (t,x,θ)) ∂D.weighted θ (t,v) =
      (∫⁻ x, f x ∂D.weighted θ (t,v)) * ψ v := by
  have hu : Measurable fun x => D.u (t,x,θ) := (D.smooth_u t ht θ).continuous.measurable
  have hb := (D.level θ t ht).measurable_lapse v
  have h1 : Measurable fun x => f x * ψ (D.u (t,x,θ)) := hf.mul (hψ.comp hu)
  have h2 : Measurable fun p : RegularLevel.level univ (fun x => D.u (t,x,θ)) v =>
      f p.val * ENNReal.ofReal ((D.level θ t ht).lapse p.val) :=
    (hf.comp measurable_subtype_coe).mul hb.ennreal_ofReal
  rw [weighted,levelMeasure_eq (D.level θ) ht,(D.level θ t ht).lintegral_slice v hf,
    (D.level θ t ht).lintegral_slice v h1,← lintegral_mul_const _ h2]
  refine lintegral_congr fun p => ?_
  have hp : D.u (t,p.val,θ) = v := p.property.2
  change f p.val * ψ (D.u (t,p.val,θ)) * _ = f p.val * _ * ψ v
  rw [hp,mul_right_comm]

/-- The section integral of `b_ω f` is at most `sup b_ω` times the section integral of `f`. -/
theorem weighted_le (ht : t ∈ K) (v : ℝ) {f w : M → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w)
    {B : ℝ≥0∞} (hB : ∀ x, w x * ENNReal.ofReal (D.b (t,x) θ) ≤ B) :
    ∫⁻ x, w x * f x ∂D.weighted θ (t,v) ≤ B * ∫⁻ x, f x ∂D.area t v θ := by
  have h1 : Measurable fun x => w x * f x := hw.mul hf
  rw [D.lintegral_weighted ht v h1,← lintegral_const_mul _ hf]
  refine lintegral_mono fun x => ?_
  rw [mul_right_comm]
  exact mul_le_mul_left (hB x) _

section Measures

variable [MeasurableSpace X] [BorelSpace X]

/-- The coarea formula on a slice. -/
theorem coarea_slice (ht : t ∈ K) (θ : Sphere) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂D.sliceVolume t = ∫⁻ v, ∫⁻ x, f x ∂D.weighted θ (t,v) := by
  have h := ((D.level θ t ht).disintegrate (stdOrthonormalBasis ℝ X) hf).2
  rw [Measure.restrict_univ] at h
  rw [D.sliceVolume_eq ht]
  refine h.trans (lintegral_congr fun v => ?_)
  rw [weighted,levelMeasure_eq (D.level θ) ht]

/-- The section integrals are jointly measurable in the time and the level. -/
theorem weighted_measurable (θ : Sphere) {f : ℝ × M → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : ℝ × ℝ => ∫⁻ x, f (q.1,x) ∂D.weighted θ q := by
  classical
  have hS : MeasurableSet (K ×ˢ (univ : Set M)) := D.time.prod .univ
  have hc : ContinuousOn (fun p : ℝ × M => D.u (p.1,p.2,θ)) (K ×ˢ univ) :=
    D.continuous_u.comp (continuous_fst.prodMk (continuous_snd.prodMk
      continuous_const)).continuousOn fun p hp => ⟨hp.1,mem_univ _⟩
  have hm : Measurable ((K ×ˢ (univ : Set M)).indicator fun p => D.u (p.1,p.2,θ)) := by
    rw [← piecewise_eq_indicator]
    exact hc.measurable_piecewise continuousOn_const hS
  exact levelMeasure_measurable D.time (D.level θ) D.volumeKernel (fun t ht => D.sliceVolume_eq ht)
    hm (fun t ht x => indicator_of_mem (show (t,x) ∈ K ×ˢ (univ : Set M) from ⟨ht,mem_univ x⟩) _) hf

/-- The bound on one slice, for every function of the level. -/
theorem slice_bound (ht : t ∈ K) {B G : ℝ≥0∞} (hB : ∀ x, ENNReal.ofReal (D.b (t,x) θ) ≤ B)
    {f : M → ℝ≥0∞} (hf : Measurable f) (hG : ∀ v, ∫⁻ x, f x ∂D.area t v θ ≤ G)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, f x * ψ (D.u (t,x,θ)) ∂D.sliceVolume t ≤ B * G * ∫⁻ v, ψ v := by
  have hu : Measurable fun x => D.u (t,x,θ) := (D.smooth_u t ht θ).continuous.measurable
  have h2 : Measurable fun x => f x * ψ (D.u (t,x,θ)) := hf.mul (hψ.comp hu)
  rw [D.coarea_slice ht θ h2,← lintegral_const_mul _ hψ]
  refine lintegral_mono fun v => (D.weighted_level ht v hf hψ).trans_le (mul_le_mul_left ?_ _)
  have h1 := D.weighted_le (θ := θ) (w := fun _ => 1) (B := B) ht v hf measurable_const
    fun x => by rw [one_mul]; exact hB x
  simp only [one_mul] at h1
  exact h1.trans (mul_le_mul_right (hG v) _)

/-- The bound on the slab for the measure `w dt dμ_t`, for every function of the level. -/
theorem slab_bound {B G : ℝ≥0∞} (hB' : B ≠ ⊤) {w : ℝ × M → ℝ≥0∞} (hw : Measurable w)
    (hB : ∀ t ∈ K, ∀ x, w (t,x) * ENNReal.ofReal (D.b (t,x) θ) ≤ B)
    {f : ℝ × M → ℝ≥0∞} (hf : Measurable f)
    (hG : ∀ v, ∫⁻ t in K, ∫⁻ x, f (t,x) ∂D.area t v θ ≤ G) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ t in K, ∫⁻ x, w (t,x) * f (t,x) * ψ (D.u (t,x,θ)) ∂D.sliceVolume t ≤
      B * G * ∫⁻ v, ψ v := by
  have hwf : Measurable fun p => w p * f p := hw.mul hf
  have h1 : ∀ t ∈ K, ∫⁻ x, w (t,x) * f (t,x) * ψ (D.u (t,x,θ)) ∂D.sliceVolume t =
      ∫⁻ v, (∫⁻ x, w (t,x) * f (t,x) ∂D.weighted θ (t,v)) * ψ v := fun t ht => by
    have hu : Measurable fun x => D.u (t,x,θ) := (D.smooth_u t ht θ).continuous.measurable
    have hs : Measurable fun x => w (t,x) * f (t,x) := hwf.comp measurable_prodMk_left
    have h2 : Measurable fun x => w (t,x) * f (t,x) * ψ (D.u (t,x,θ)) := hs.mul (hψ.comp hu)
    rw [D.coarea_slice ht θ h2]
    exact lintegral_congr fun v => D.weighted_level ht v hs hψ
  have h2 : Measurable fun q : ℝ × ℝ => (∫⁻ x, w (q.1,x) * f (q.1,x) ∂D.weighted θ q) * ψ q.2 :=
    (D.weighted_measurable θ hwf).mul (hψ.comp measurable_snd)
  rw [setLIntegral_congr_fun D.time h1,lintegral_lintegral_swap h2.aemeasurable,
    ← lintegral_const_mul _ hψ]
  refine lintegral_mono fun v => ?_
  have h3 : Measurable fun t => ∫⁻ x, w (t,x) * f (t,x) ∂D.weighted θ (t,v) :=
    (D.weighted_measurable θ hwf).comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const _ h3]
  refine mul_le_mul_left ?_ _
  calc ∫⁻ t in K, ∫⁻ x, w (t,x) * f (t,x) ∂D.weighted θ (t,v)
      ≤ ∫⁻ t in K, B * ∫⁻ x, f (t,x) ∂D.area t v θ :=
        setLIntegral_mono' D.time fun t ht => D.weighted_le ht v
          (hf.comp measurable_prodMk_left) (hw.comp measurable_prodMk_left) (hB t ht)
    _ = B * ∫⁻ t in K, ∫⁻ x, f (t,x) ∂D.area t v θ := lintegral_const_mul' _ _ hB'
    _ ≤ B * G := mul_le_mul_right (hG v) _

end Measures

end Curvature.Aggregation.TensorCoarea.LevelSlab
