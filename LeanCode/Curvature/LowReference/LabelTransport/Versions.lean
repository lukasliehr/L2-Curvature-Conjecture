import Curvature.Cartan.Represented.Joint

/-!
# Radial representatives with ordinary kernel values

For Lemma `st:fd180-6:transport`. Let F be a joint spectral representative of an integrable family
of weighted classes. There is one joint version of the positive radial transform whose value is the
ordinary kernel integral at every label and every angle where the radial input
`λ ↦ 1_{λ>0} λ³ F(γ,λω)` lies in `L¹ ∩ L²`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.LowReference.LabelTransport

open Angular (Space Sphere σ)
open Atoms (FourierScale.integral_rep FourierScale.kernel FourierScale.ordinary)
open Atoms.Radial (W measurable_raw product raw slices transform)
open Cartan (Coefficients Plancherel.Joint Plancherel.joint_exists Plancherel.profile)

variable {Γ : Type*} [MeasurableSpace Γ]

/-- The radial input `1_{λ>0} λ³ F(γ,λω)` as a joint function of the label, the angle and λ -/
def radialInput (F : Γ × Space → ℂ) (z : (Γ × Sphere) × ℝ) : ℂ :=
  raw (fun ξ => F (z.1.1,ξ)) (z.1.2,z.2)

/-- The labels and angles whose radial input lies in `L¹ ∩ L²` -/
def regular (F : Γ × Space → ℂ) : Set (Γ × Sphere) :=
  {z | Integrable (fun r => radialInput F (z,r)) ∧ MemLp (fun r => radialInput F (z,r)) 2}

open Classical in
/-- The kernel integral at regular labels and angles, and the values of V elsewhere -/
def patched (F : Γ × Space → ℂ) (V : (Γ × Sphere) × ℝ → ℂ) (z : (Γ × Sphere) × ℝ) : ℂ :=
  if z.1 ∈ regular F then FourierScale.ordinary (fun r => radialInput F (z.1,r)) z.2 else V z

variable {F : Γ × Space → ℂ} {V : (Γ × Sphere) × ℝ → ℂ}

theorem radialInput_measurable (hF : Measurable F) : Measurable (radialInput F) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    ((measurable_snd.pow_const 3).smul (hF.comp (measurable_fst.fst.prodMk
      (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst.snd))))) measurable_const

theorem regular_measurable (hF : Measurable F) : MeasurableSet (regular F) := by
  have hH := radialInput_measurable hF
  have hs (z : Γ × Sphere) :
      AEStronglyMeasurable (fun r => radialInput F (z,r)) (volume : Measure ℝ) :=
    (hH.comp measurable_prodMk_left).aestronglyMeasurable
  have h₁ : MeasurableSet {z : Γ × Sphere | ∫⁻ r : ℝ, ‖radialInput F (z,r)‖ₑ < ⊤} :=
    measurableSet_lt hH.enorm.lintegral_prod_right' measurable_const
  have h₂ : MeasurableSet {z : Γ × Sphere | ∫⁻ r : ℝ, ‖radialInput F (z,r)‖ₑ ^ (2:ℝ) < ⊤} :=
    measurableSet_lt (hH.enorm.pow_const (2:ℝ)).lintegral_prod_right' measurable_const
  convert h₁.inter h₂ using 1
  ext z
  have h₃ := eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (μ := (volume : Measure ℝ))
    (f := fun r => radialInput F (z,r)) two_ne_zero ENNReal.ofNat_ne_top
  rw [ENNReal.toReal_ofNat] at h₃
  exact ⟨fun h => ⟨h.1.2,h₃.mp h.2.2⟩,fun h => ⟨⟨hs z,h.1⟩,hs z,h₃.mpr h.2⟩⟩

theorem patched_measurable (hF : Measurable F) (hV : Measurable V) : Measurable (patched F V) := by
  have hH := radialInput_measurable hF
  have hk : Measurable fun z : ((Γ × Sphere) × ℝ) × ℝ =>
      FourierScale.kernel z.2 z.1.2 * radialInput F (z.1.1,z.2) := by
    refine Measurable.mul ?_ (hH.comp (measurable_fst.fst.prodMk measurable_snd))
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_snd.mul measurable_fst.snd)).mul_const _)
  exact Measurable.ite (measurable_fst (regular_measurable hF))
    hk.stronglyMeasurable.integral_prod_right'.measurable hV

omit [MeasurableSpace Γ] in
theorem patched_regular {z : Γ × Sphere} (h : z ∈ regular F) (v : ℝ) :
    patched F V (z,v) = FourierScale.ordinary (fun r => radialInput F (z,r)) v := if_pos h

omit [MeasurableSpace Γ] in
theorem patched_other {z : Γ × Sphere} (h : z ∉ regular F) (v : ℝ) :
    patched F V (z,v) = V (z,v) := if_neg h

/-- Every version of the transform at one label stays a version after the change of its values. -/
theorem patched_rep (hF : Measurable F) (hV : Measurable V) {γ : Γ} {g : W}
    (hg : g.rep =ᵐ[volume] fun ξ => F (γ,ξ))
    (h : (fun z : Sphere × ℝ => V ((γ,z.1),z.2)) =ᵐ[product] transform g) :
    (fun z : Sphere × ℝ => patched F V ((γ,z.1),z.2)) =ᵐ[product] transform g := by
  have hm : Measurable fun ξ => F (γ,ξ) := hF.comp measurable_prodMk_left
  have hv : Measurable fun z : Sphere × ℝ => patched F V ((γ,z.1),z.2) :=
    (patched_measurable hF hV).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hv
    (Lp.stronglyMeasurable (transform g)).measurable)).mpr ?_
  filter_upwards [slices hm hg,Measure.ae_ae_of_ae_prod h] with θ hθ hθ'
  by_cases hz : (γ,θ) ∈ regular F
  · obtain ⟨h₁,h₂⟩ := hz
    have h₃ := (FourierScale.integral_rep h₁ h₂).2.2
    have h₄ : Fourier.ProductL2.slice volume (raw fun ξ => F (γ,ξ)) θ = h₂.toLp _ :=
      Fourier.ProductL2.slice_eq h₂
    have h₅ := hθ.2.2
    rw [h₄] at h₅
    filter_upwards [h₃,h₅] with v hv₁ hv₂
    exact (patched_regular ⟨h₁,h₂⟩ v).trans (hv₁.symm.trans hv₂.symm)
  · filter_upwards [hθ'] with v hv₁
    exact (patched_other hz v).trans hv₁

/-- One joint version of the radial transforms with ordinary values at every label and angle with
radial input in `L¹ ∩ L²`. -/
theorem exists_ordinary {ν : Measure Γ} {c : Coefficients ν} (hF : Measurable F)
    (h : ∀ᵐ γ ∂ν, ⇑(c.z γ) =ᵐ[volume] W.weight fun ξ => F (γ,ξ)) :
    ∃ Q : Plancherel.Joint c, ∀ γ θ, Integrable (fun r => raw (fun ξ => F (γ,ξ)) (θ,r)) →
      MemLp (fun r => raw (fun ξ => F (γ,ξ)) (θ,r)) 2 → ∀ v, Q.fibre (γ,θ) v =
        FourierScale.ordinary (fun r => raw (fun ξ => F (γ,ξ)) (θ,r)) v := by
  obtain ⟨Q₀⟩ := Plancherel.joint_exists c
  refine ⟨⟨patched F Q₀.value,patched_measurable hF Q₀.measurable,?_⟩,
    fun γ θ h₁ h₂ v => patched_regular (z := (γ,θ)) ⟨h₁,h₂⟩ v⟩
  filter_upwards [h,Q₀.rep] with γ hγ hQ
  exact patched_rep (g := ⟨c.z γ⟩) hF Q₀.measurable ((W.rep_iff ⟨c.z γ⟩ _).mpr hγ) hQ

end Curvature.LowReference.LabelTransport
