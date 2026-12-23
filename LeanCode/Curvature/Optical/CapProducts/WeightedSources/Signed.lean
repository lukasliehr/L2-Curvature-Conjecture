import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.Optical.CapProducts.WeightedSources.Data
import Curvature.Optical.CapProducts.WeightedSources.Symbols

/-!
# The integrals of a cap as signed caps of the transport data

For Lemma `st:fd136-5:weighted-sources`. The smooth orthonormal frame `(E_i)` is a frame with Borel
components. By polar substitution the integral `A^ν_{Gw^{⊗k}}h` over the annulus is the signed cap
of the transport data, taken over the angles with the radial transform of h. The exceptional angles
of the two radial transforms are null, and the two masses agree.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation.Spectral (annulus angularMul angularMul_ray exceptional synthesis F_apply)
open Angular (Space Sphere σ)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.FixedData
open Initial.Differentiate (unit)
open TransportCap (Cap power)

variable {q : RayChoices} {S η : ℝ}

/-- The smooth orthonormal frame `(E_i)` as a frame with Borel components on the slab. -/
def rayFrame (D : FixedData q.toFixedChoices S η) :
    TransportCap.SliceFrame (raySlab D.toFixedInput).slab where
  basis p := open Classical in if hp : p.1 ∈ Icc 0 S then (D.frame.exists_basis_at hp).choose
    else (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  ortho p hp := by
    have h1 : p.1 ∈ Icc 0 S := hp
    simp only [h1,dite_true]
    exact (D.frame.exists_basis_at hp).choose_spec.2
  borel i χ hχ := by
    have h1 : Measurable fun p : ↥(Icc 0 S ×ˢ χ.source) => D.frame.E i p :=
      (frame_measurable D i).comp (g := fun p : ↥(region S) => D.frame.E i p)
        (f := fun p : ↥(Icc 0 S ×ˢ χ.source) => ⟨p,p.2.1,mem_univ _⟩)
        (measurable_subtype_coe.subtype_mk)
    have h2 : Measurable fun p : ↥(Icc 0 S ×ˢ χ.source) => fderiv ℝ χ p.val.2 :=
      (measurable_fderiv ℝ χ).comp (measurable_snd.comp measurable_subtype_coe)
    have h3 : Measurable fun p : ↥(Icc 0 S ×ˢ χ.source) => fderiv ℝ χ p.val.2 (D.frame.E i p) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp (h2.prodMk h1)
    refine (congrArg Measurable (funext fun p : ↥(Icc 0 S ×ˢ χ.source) => ?_)).mpr h3
    change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ p.val.2 : Space →L[ℝ] Space) _ = _
    rw [mfderiv_eq_fderiv,dif_pos p.2.1,(D.frame.exists_basis_at p.2.1).choose_spec.1 i]
    rfl

variable (D : FixedData q.toFixedChoices S η) (E : CapDatum D)

theorem frame_vector {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (v : Space) :
    (rayFrame D).vector p v = D.components p v := by
  refine congrArg (WithLp.toLp 2) (funext fun i => congrArg (D.slab.slice p v) ?_)
  change (open Classical in if hp : p.1 ∈ Icc 0 S then (D.frame.exists_basis_at hp).choose
    else (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) i = _
  rw [dif_pos hp]
  exact (D.frame.exists_basis_at hp).choose_spec.1 i

/-- At almost every angle the radial transform of `η_ν h` is `η_ν` times the transform of h. -/
theorem transform_ae : ∀ᵐ ω ∂σ, ∀ s : ℝ, Aggregation.Spectral.F (angularMul E.χ E.h) s ω =
    (E.χ ω : ℂ) * (rayCap D E).F 0 ω s := by
  have h1 : ∀ᵐ ω ∂σ, ω ∉ exceptional (angularMul E.χ E.h) :=
    (E.weighted_datum.plancherel (Aggregation.Spectral.cap_support D.spectral)).good
  filter_upwards [h1,(rayCap D E).good_ae (a := 0) (by simp)] with ω hω hm s
  have h2 (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) (hn : r ∉ (rayCap D E).annulus) :
      E.h (r • (ω : Space)) = 0 :=
    (rayCap D E).annular _ (by rwa [TransportCap.Datum.ray_norm ω hr])
  have h3 : (rayCap D E).annulus ⊆ Ioi 0 := fun r hr => TransportCap.Datum.annulus_pos hr
  rw [F_apply hω,TransportCap.Datum.F,if_pos hm,← integral_const_mul,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi h3 fun r hr => ?_]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    beta_reduce
    rw [angularMul_ray _ _ _ hr,TransportCap.Datum.h,zpow_zero,Complex.ofReal_one,one_mul]
    change _ = (E.χ ω : ℂ) * (_ * (E.h (r • (ω : Space)) * (r:ℂ)^2))
    ring
  · beta_reduce
    rw [TransportCap.Datum.h]
    change (E.χ ω : ℂ) * (_ * (_ * E.h (r • (ω : Space)) * (r:ℂ)^2)) = 0
    rw [h2 r hr.1 hr.2]
    ring

/-- The two masses agree. -/
theorem rayCap_γ : (rayCap D E).γ = E.γ := by
  have h1 := E.ofReal_γ
  have h2 : ENNReal.ofReal ((rayCap D E).γ ^ 2) = ENNReal.ofReal (E.γ ^ 2) := by
    rw [ENNReal.ofReal_pow E.γ_nonneg,h1,TransportCap.square_norm,TransportCap.Datum.γ_sq]
    refine lintegral_congr fun ξ => ?_
    have h3 := E.mem (unit ξ)
    change ENNReal.ofReal (E.χ (unit ξ)) * ‖E.h ξ‖ₑ^2 = _
    rw [angularMul,enorm_mul,mul_pow,← ofReal_norm ((√(E.χ (unit ξ)) : ℝ) : ℂ),Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt h3.1]
  have h3 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp h2
  exact (sq_eq_sq₀ (rayCap D E).toDatum.γ_nonneg E.γ_nonneg).mp h3

variable {D}

/-- The integral `A^ν_{Gw^{⊗k}}h` is the signed cap of the transport data. -/
theorem signed_op {G : ℝ × Space → Sphere → ℝ} {k : ℕ}
    (hG : D.Amplitude (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ))) {p : ℝ × Space}
    (hp : p ∈ region S) : (rayCap D E).signed (rayFrame D) 0 k G p =
      E.op _ (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p := by
  have hc : MeasurableSet D.cap := D.spectral.cap_measurable
  obtain ⟨C,hC⟩ := hG.bounded p hp
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC _ D.spectral.center_mem)
  set a := D.tensor k (fun p θ => ((G p θ : ℝ) : ℂ)) p with ha
  have h1 : synthesis (angle D p) a (angularMul E.χ E.h) =
      synthesis (angle D p) (D.cap.indicator a) (angularMul E.χ E.h) := by
    rw [Aggregation.Spectral.synthesis_angular_weight,
      Aggregation.Spectral.synthesis_angular_weight]
    refine congrArg (fun b => synthesis (angle D p) b E.h) (funext fun ω => ?_)
    by_cases hω : ω ∈ D.cap
    · rw [indicator_of_mem hω]
    · rw [E.off ω hω,Complex.ofReal_zero,zero_smul,zero_smul]
  have h2 (ω : Sphere) : ‖D.cap.indicator a ω‖ ≤ C := by
    by_cases hω : ω ∈ D.cap
    · rw [indicator_of_mem hω]
      exact hC ω hω
    · rw [indicator_of_notMem hω,norm_zero]
      exact h0
  rw [(E.op_class hG hp).2,op_synthesis D hG E.class_represents hp,h1,
    E.weighted_datum.synthesis_angular (Aggregation.Spectral.cap_support D.spectral)
      (angle_measurable D hp) (amplitude_point D hG hp) h2]
  change ∫ ω in (rayCap D E).cap, _ ∂σ = _
  rw [rayCap_cap,← integral_indicator hc]
  refine integral_congr_ae ?_
  filter_upwards [transform_ae D E] with ω hω
  by_cases h3 : ω ∈ D.cap
  · rw [indicator_of_mem h3,indicator_of_mem h3,hω]
    change ((E.χ ω : ℂ) * (rayCap D E).F 0 ω (angle D p ω)) •
      power k ((rayFrame D).vector p (D.w p ω)) ((G p ω : ℝ) : ℂ) = _
    rw [frame_vector D hp.1]
    rfl
  · rw [indicator_of_notMem h3,indicator_of_notMem h3,smul_zero]

end Curvature.Optical.CapProducts
