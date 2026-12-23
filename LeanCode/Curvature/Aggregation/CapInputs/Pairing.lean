import Curvature.Aggregation.CapInputs.GeometryClaims
import Curvature.Aggregation.CapInputs.ScalarData

/-!
# The scalar pairing of two caps

The pairing
`𝒢_{νν'}[B] = ∫_M ∬ e^{iΦ} η_ν(ω) η_ν'(ω') B v(ξ) conj (v(ξ')) dξ dξ' dμ₄`
of Definition `st:fm144-1:geometry-cap-input`, with `ξ = λω`, `ξ' = λ'ω'` and
`Φ = λu_ω - λ'u_ω'`. It is defined for every positive phase on a normal product over `ℝ³`, every
pair of angular weights and every physical measure, so that slices are included. The weights of a
cap pair vanish off the product of the closed annular caps. For absolutely integrable densities the
pairing is the integral over the product measure, and in polar coordinates the frequency measures
are `λ² dλ dω` with the round measure.
-/

open Filter Set MeasureTheory Metric
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Initial.Differentiate (unit unit_measurable)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)

/-! ### Polar coordinates -/

/-- The point `ξ = λω`. -/
def rayPoint (p : ℝ × Sphere) : Space := p.1 • (p.2 : Space)

/-- The measure `λ² dλ dω` on `(0,∞) × S²`. -/
def polarMeasure : Measure (ℝ × Sphere) :=
  ((volume.restrict (Ioi (0:ℝ))).prod σ).withDensity fun p => ENNReal.ofReal (p.1 ^ 2)

theorem rayPoint_measurable : Measurable rayPoint :=
  (by unfold rayPoint; fun_prop : Continuous rayPoint).measurable

theorem polar_map : polarMeasure.map rayPoint = volume := by
  refine Measure.ext fun A hA => ?_
  have h := Coarea.Polar.lintegral_weight (f := A.indicator 1) (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA] at h
  rw [Measure.map_apply rayPoint_measurable hA,polarMeasure,
    withDensity_apply _ (rayPoint_measurable hA),h,
    ← lintegral_indicator (rayPoint_measurable hA)]
  refine lintegral_congr fun p => ?_
  by_cases hp : rayPoint p ∈ A
  · rw [indicator_of_mem (show p ∈ rayPoint ⁻¹' A from hp)]
    change _ = ENNReal.ofReal (p.1 ^ 2) * A.indicator 1 (rayPoint p)
    rw [indicator_of_mem hp,Pi.one_apply,mul_one]
  · rw [indicator_of_notMem (show p ∉ rayPoint ⁻¹' A from hp)]
    change _ = ENNReal.ofReal (p.1 ^ 2) * A.indicator 1 (rayPoint p)
    rw [indicator_of_notMem hp,mul_zero]

instance polar_finite : SFinite polarMeasure := by
  unfold polarMeasure
  infer_instance

theorem polar_pos : ∀ᵐ p ∂polarMeasure, 0 < p.1 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

theorem rayPoint_eq {p : ℝ × Sphere} (hp : 0 < p.1) :
    ‖rayPoint p‖ = p.1 ∧ unit (rayPoint p) = p.2 :=
  ⟨by rw [rayPoint,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg hp.le],
    TransportCap.Datum.unit_ray p.2 hp⟩

/-! ### The pairing -/

section General

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)
    (η η' : Sphere → ℝ) (v : Space → ℂ)

/-- The weight `η(ω) η'(ω') v(ξ) conj (v(ξ'))` of two frequencies `ξ = λω`, `ξ' = λ'ω'`. -/
def pairWeight (z : Space × Space) : ℂ :=
  ((η (unit z.1) * η' (unit z.2) : ℝ) : ℂ) * (v z.1 * conj (v z.2))

/-- The integrand `e^{iΦ} η(ω) η'(ω') B v(ξ) conj (v(ξ'))` with `Φ = λu_ω - λ'u_ω'`. -/
def pairDensity (B : Event → Space × Space → ℂ) (q : Event) (z : Space × Space) : ℂ :=
  Complex.exp (Complex.I * ↑(Canonical.Φ P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖)) *
    (pairWeight η η' v z * B q z)

/-- The frequency integral at a point of the slab. -/
def pairSection (B : Event → Space × Space → ℂ) (q : Event) : ℂ :=
  ∫ z, pairDensity P η η' v B q z

/-- The pairing `𝒢[B]` for the physical measure `μ`. -/
def pairing (μ : Measure Event) (B : Event → Space × Space → ℂ) : ℂ :=
  ∫ q, pairSection P η η' v B q ∂μ

variable {P η η' v} {μ : Measure Event} {B B' : Event → Space × Space → ℂ}

theorem pairDensity_norm (q : Event) (z : Space × Space) :
    ‖pairDensity P η η' v B q z‖ = ‖pairWeight η η' v z * B q z‖ := by
  rw [pairDensity,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- The pairing depends only on the values of the symbol at the points of the slab and at the
frequencies with a nonzero weight. -/
theorem pairing_congr (h : ∀ᵐ q ∂μ, ∀ z, pairWeight η η' v z ≠ 0 → B q z = B' q z) :
    pairing P η η' v μ B = pairing P η η' v μ B' := by
  refine integral_congr_ae (h.mono fun q hq => integral_congr_ae (.of_forall fun z => ?_))
  by_cases hz : pairWeight η η' v z = 0
  · simp only [pairDensity,hz,zero_mul]
  · simp only [pairDensity,hq z hz]

theorem pairing_smul (c : ℂ) :
    pairing P η η' v μ (fun q z => c * B q z) = c * pairing P η η' v μ B := by
  rw [pairing,pairing,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change (∫ z, _) = c * ∫ z, _
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z => by simp only [pairDensity]; ring)

/-- The opposite order of the two factors gives the conjugate. -/
theorem pairing_conj : conj (pairing P η η' v μ B) =
    pairing P η' η v μ fun q z => conj (B q z.swap) := by
  rw [pairing,pairing,← integral_conj]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change conj (∫ z, _) = ∫ z, _
  rw [← integral_conj]
  refine (integral_prod_swap (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
    fun z => conj (pairDensity P η η' v B q z)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h : conj (Complex.exp (Complex.I * ↑(Canonical.Φ P q (unit z.2) (unit z.1) ‖z.2‖ ‖z.1‖))) =
      Complex.exp (Complex.I * ↑(Canonical.Φ P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖)) := by
    rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
    congr 1
    simp only [Canonical.Φ]
    push_cast
    ring
  simp only [pairDensity,pairWeight,Prod.fst_swap,Prod.snd_swap,map_mul,h,Complex.conj_conj,
    Complex.conj_ofReal]
  push_cast
  ring

section Product

variable [SFinite μ] (hμ : ∀ᵐ q ∂μ, q.1 ∈ J.carrier)
include hμ

omit [SFinite μ] in
/-- The oscillating factor is Borel up to a null set. -/
theorem phase_factor_measurable : AEStronglyMeasurable (fun p : Event × (Space × Space) =>
    Complex.exp (Complex.I * ↑(Canonical.Φ P p.1 (unit p.2.1) (unit p.2.2) ‖p.2.1‖ ‖p.2.2‖)))
      (μ.prod volume) := by
  let A : Set (Event × Sphere) := PhaseSlab.space J Space ×ˢ univ
  have hA : MeasurableSet A := ((PhaseSlab.carrier_measurable J).prod .univ).prod .univ
  have hc : ContinuousOn (fun p : Event × Sphere => P.phase p.2 p.1) A :=
    PhaseSlab.joint_continuousOn (PhaseSlab.joint_u (P := P))
  have hg := TransportCap.extend_measurable hA
    (continuousOn_iff_continuous_restrict.mp hc).measurable
  let g := A.indicator fun p : Event × Sphere => P.phase p.2 p.1
  have h₁ : Measurable fun p : Event × (Space × Space) => g (p.1,unit p.2.1) :=
    hg.comp (measurable_fst.prodMk (unit_measurable.comp (measurable_fst.comp measurable_snd)))
  have h₂ : Measurable fun p : Event × (Space × Space) => g (p.1,unit p.2.2) :=
    hg.comp (measurable_fst.prodMk (unit_measurable.comp (measurable_snd.comp measurable_snd)))
  have h₃ : Measurable fun p : Event × (Space × Space) => Complex.exp (Complex.I *
      ↑(‖p.2.1‖ * g (p.1,unit p.2.1) - ‖p.2.2‖ * g (p.1,unit p.2.2))) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (((measurable_norm.comp (measurable_fst.comp measurable_snd)).mul h₁).sub
        ((measurable_norm.comp (measurable_snd.comp measurable_snd)).mul h₂))))
  refine ⟨_,h₃.stronglyMeasurable,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
  have h (θ : Sphere) : g (p.1,θ) = P.phase θ p.1 :=
    indicator_of_mem (show (p.1,θ) ∈ A from ⟨⟨hp,mem_univ _⟩,mem_univ _⟩) _
  rw [h,h]
  rfl

variable (h : Integrable (fun p : Event × (Space × Space) => pairWeight η η' v p.2 * B p.1 p.2)
    (μ.prod volume))
include h

/-- For an absolutely integrable density the pairing is the integral for the product measure. -/
theorem pairing_prod : Integrable (fun p : Event × (Space × Space) =>
    pairDensity P η η' v B p.1 p.2) (μ.prod volume) ∧
      pairing P η η' v μ B = ∫ p, pairDensity P η η' v B p.1 p.2 ∂μ.prod volume := by
  have hi : Integrable (fun p : Event × (Space × Space) => pairDensity P η η' v B p.1 p.2)
      (μ.prod volume) := h.mono ((phase_factor_measurable hμ).mul h.1)
    (.of_forall fun p => (pairDensity_norm p.1 p.2).le)
  exact ⟨hi,(integral_prod _ hi).symm⟩

theorem pairing_add (h' : Integrable (fun p : Event × (Space × Space) =>
    pairWeight η η' v p.2 * B' p.1 p.2) (μ.prod volume)) :
    pairing P η η' v μ (fun q z => B q z + B' q z) =
      pairing P η η' v μ B + pairing P η η' v μ B' := by
  have h₁ := pairing_prod (P := P) hμ h
  have h₂ := pairing_prod (P := P) hμ h'
  have h₃ : Integrable (fun p : Event × (Space × Space) =>
      pairWeight η η' v p.2 * (B p.1 p.2 + B' p.1 p.2)) (μ.prod volume) :=
    (h.add h').congr (.of_forall fun p => (mul_add _ _ _).symm)
  have h₄ := pairing_prod (P := P) (B := fun q z => B q z + B' q z) hμ h₃
  rw [h₁.2,h₂.2,h₄.2,← integral_add h₁.1 h₂.1]
  exact integral_congr_ae (.of_forall fun p => by simp only [pairDensity]; ring)

/-- The pairing in polar coordinates `ξ = λω`, `ξ' = λ'ω'` with the measures `λ² dλ dω`. -/
theorem pairing_polar : pairing P η η' v μ B = ∫ q, ∫ w : (ℝ × Sphere) × (ℝ × Sphere),
    Complex.exp (Complex.I * ↑(w.1.1 * P.phase w.1.2 q - w.2.1 * P.phase w.2.2 q)) *
      (((η w.1.2 * η' w.2.2 : ℝ) : ℂ) * (v (rayPoint w.1) * conj (v (rayPoint w.2))) *
        B q (rayPoint w.1,rayPoint w.2)) ∂(polarMeasure.prod polarMeasure) ∂μ := by
  have hm : (volume : Measure (Space × Space)) =
      (polarMeasure.prod polarMeasure).map (Prod.map rayPoint rayPoint) := by
    rw [← Measure.map_prod_map _ _ rayPoint_measurable rayPoint_measurable,polar_map]
    rfl
  refine integral_congr_ae ((pairing_prod (P := P) hμ h).1.prod_right_ae.mono fun q hq => ?_)
  change (∫ z, pairDensity P η η' v B q z) = _
  have hq' := hq.aestronglyMeasurable
  rw [hm] at hq' ⊢
  rw [integral_map (rayPoint_measurable.prodMap rayPoint_measurable).aemeasurable hq']
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae polar_pos,
    Measure.quasiMeasurePreserving_snd.ae polar_pos] with w h₁ h₂
  simp only [pairDensity,pairWeight,Prod.map_apply',Canonical.Φ,
    (rayPoint_eq h₁).1,(rayPoint_eq h₁).2,(rayPoint_eq h₂).1,(rayPoint_eq h₂).2]

end Product

/-- For the volume of a slice the pairing is the integral over the slice. -/
theorem pairing_slice (t : ℝ) : pairing P η η' v ((PhaseSlab.sliceVolume D t).map (Prod.mk t)) B =
    ∫ x, pairSection P η η' v B (t,x) ∂PhaseSlab.sliceVolume D t :=
  (MeasurableEmbedding.prodMk_left t MeasurableEmbedding.id).integral_map _

end General

/-! ### The cap pair -/

variable {S Kg : ℝ}

/-- The volumes of the slab and of its slices are s-finite measures on the slab. -/
theorem ChartedSlab.physical_measures (G : ChartedSlab S Kg) : SFinite G.dV ∧
    (∀ᵐ q ∂G.dV, q.1 ∈ Icc 0 S) ∧ ∀ t ∈ Icc 0 S,
      SFinite ((PhaseSlab.sliceVolume G.slab t).map (Prod.mk t)) ∧
        ∀ᵐ q ∂(PhaseSlab.sliceVolume G.slab t).map (Prod.mk t), q.1 ∈ Icc 0 S := by
  refine ⟨?_,G.dV_mem,fun t ht => ⟨?_,?_⟩⟩
  · haveI := TransportCap.volume_sigmaFinite G.slab
    exact inferInstanceAs (SFinite (PhaseSlab.slabVolume G.slab))
  · haveI := (PhaseSlab.sliceVolume_properties G.slab t).2.2
    infer_instance
  · exact (ae_map_iff measurable_prodMk_left.aemeasurable
      (measurable_fst measurableSet_Icc)).mpr (.of_forall fun _ => ht)

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G)

/-- The closed annular cap `{λω : Λ/2 ≤ λ ≤ 2Λ, ω ∈ B_ν}`. -/
def annularCap (m : Fin 2) : Set Space :=
  {ξ | ‖ξ‖ ∈ Icc (P.spectral.Λ / 2) (2 * P.spectral.Λ) ∧ unit ξ ∈ P.B m}

/-- The pairing `𝒢_{νν'}[B]` of the two caps in the order `(ν,ν')`, for the physical measure `μ`. -/
def pairing (μ : Measure Event) (B : Event → Space × Space → ℂ) : ℂ :=
  CapInputs.pairing G.phase (P.η 0) (P.η 1) P.spectral.v μ B

/-- The weight vanishes off the product of the closed annular caps. -/
theorem weight_off {z : Space × Space} (hz : z ∉ P.annularCap 0 ×ˢ P.annularCap 1) :
    pairWeight (P.η 0) (P.η 1) P.spectral.v z = 0 := by
  have h (m : Fin 2) (ξ : Space) (hξ : ξ ∉ P.annularCap m) :
      P.spectral.v ξ = 0 ∨ P.η m (unit ξ) = 0 := by
    by_contra! h
    refine hξ ⟨by_contra fun h₁ => h.1 (P.spectral.annular ξ h₁),by_contra fun h₁ => h.2 ?_⟩
    exact (P.cap m).off_cap _ h₁
  rw [pairWeight]
  by_cases h₁ : z.1 ∈ P.annularCap 0
  · rcases h 1 z.2 (fun h₂ => hz ⟨h₁,h₂⟩) with h₂ | h₂ <;> simp [h₂]
  · rcases h 0 z.1 h₁ with h₂ | h₂ <;> simp [h₂]

/-- The pairing is the integral over the product of the two closed annular caps. -/
theorem pairing_caps (μ : Measure Event) (B : Event → Space × Space → ℂ) : P.pairing μ B =
    ∫ q, (∫ z in P.annularCap 0 ×ˢ P.annularCap 1,
      pairDensity G.phase (P.η 0) (P.η 1) P.spectral.v B q z) ∂μ :=
  integral_congr_ae (.of_forall fun q => (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun z hz => by rw [pairDensity,P.weight_off hz,zero_mul,mul_zero]).symm)

/-- The pairing in the order `(ν',ν)` is the conjugate. -/
theorem pairing_swap (μ : Measure Event) (B : Event → Space × Space → ℂ) :
    conj (P.pairing μ B) = P.swap.pairing μ fun q z => conj (B q z.swap) := pairing_conj

end ScalarPair

end Curvature.Aggregation.CapInputs
