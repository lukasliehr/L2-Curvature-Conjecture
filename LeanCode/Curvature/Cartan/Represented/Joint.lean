import Curvature.Cartan.Plancherel

/-!
# Joint radial profiles

Definition 122.11 (`st:cartan-wave:represented`), step 2. A joint
representative is determined for almost every parameter and almost
every angle, as an a.e. class on the full real line.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real
noncomputable section

namespace Curvature.Cartan
open Angular (Sphere σ)
open Atoms.Radial

variable {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}

structure Coefficients (ν : Measure Γ) where
  z : Γ → Square
  measurable : AEStronglyMeasurable z ν
  finite : (∫⁻ γ, ‖z γ‖ₑ ∂ν) < ⊤

def Coefficients.budget (c : Coefficients ν) := ∫⁻ γ, ‖c.z γ‖ₑ ∂ν

theorem Coefficients.integrable (c : Coefficients ν) : Integrable c.z ν :=
  ⟨c.measurable,hasFiniteIntegral_iff_enorm.mpr c.finite⟩

namespace Plancherel

structure Joint (c : Coefficients ν) where
  value : (Γ × Sphere) × ℝ → ℂ
  measurable : Measurable value
  rep : ∀ᵐ γ ∂ν, (fun z : Sphere × ℝ => value ((γ,z.1),z.2)) =ᵐ[product] profile (c.z γ)

theorem profile_integrable (c : Coefficients ν) :
    Integrable (fun γ => profile (c.z γ)) ν :=
  profile.integrable_comp c.integrable

theorem joint_exists (c : Coefficients ν) : Nonempty (Joint c) := by
  letI : SeparableSpace (Lp ℝ 2 product) := Atoms.Background.angle_line.2.2.2.2.2
  obtain ⟨f,hf,he⟩ := Fourier.ProductL2.joint_ae (profile_integrable c).1
  exact ⟨⟨fun z => f (z.1.1,z.1.2,z.2), hf.measurable.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)),he⟩⟩

namespace Joint
variable {c : Coefficients ν} (Q : Joint c)

def fibre (z : Γ × Sphere) (v : ℝ) := Q.value (z,v)
def size (z : Γ × Sphere) := eLpNorm (Q.fibre z) 2 volume

theorem measurable_fibre (z : Γ × Sphere) : Measurable (Q.fibre z) :=
  Q.measurable.comp measurable_prodMk_left

theorem measurable_size : Measurable Q.size :=
  Fourier.ProductL2.measurable_norm volume Q.measurable.stronglyMeasurable

theorem section_ae :
    ∀ᵐ γ ∂ν, ∀ᵐ w ∂σ, Q.fibre (γ,w) =ᵐ[volume] J (profile (c.z γ)) w := by
  filter_upwards [Q.rep] with γ hγ
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hγ, section_rep (profile (c.z γ))]
    with w hw hp using hw.trans hp

theorem integral_size :
    (∫⁻ z, Q.size z ∂ν.prod σ) ≤ ENNReal.ofReal (2 * √2 * π) * c.budget := by
  rw [lintegral_prod _ Q.measurable_size.aemeasurable, Coefficients.budget,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [Q.section_ae] with γ hγ
  refine Eq.trans_le (lintegral_congr_ae ?_) (angle_le (c.z γ))
  filter_upwards [hγ] with w hw
  exact (eLpNorm_congr_ae hw).trans (Lp.enorm_def _).symm

theorem finite_size : (∫⁻ z, Q.size z ∂ν.prod σ) < ⊤ :=
  Q.integral_size.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top c.finite)

theorem mem_fibre : ∀ᵐ z ∂ν.prod σ, MemLp (Q.fibre z) 2 volume :=
  (ae_lt_top Q.measurable_size Q.finite_size.ne).mono fun z hz =>
    ⟨(Q.measurable_fibre z).aestronglyMeasurable, hz⟩

theorem fibre_ae (Q' : Joint c) :
    ∀ᵐ z ∂ν.prod σ, Q.fibre z =ᵐ[volume] Q'.fibre z := by
  let F : (Γ × Sphere) × ℝ → ℂ := fun z => Q.value z - Q'.value z
  have hm : Measurable F := Q.measurable.sub Q'.measurable
  have hz : ∀ᵐ z ∂ν.prod σ, (∫⁻ v, ‖F (z,v)‖ₑ) = 0 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hm.enorm.lintegral_prod_right' (ν := volume)) measurable_const)).mpr ?_
    filter_upwards [Q.section_ae,Q'.section_ae] with γ h h'
    filter_upwards [h,h'] with w hw hw'
    refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
    filter_upwards [hw.trans hw'.symm] with v hv
    change ‖Q.fibre (γ,w) v - Q'.fibre (γ,w) v‖ₑ = 0
    rw [hv,sub_self,enorm_zero]
  filter_upwards [hz] with z h
  have he := (lintegral_eq_zero_iff (hm.enorm.comp (measurable_prodMk_left (x := z)))).mp h
  filter_upwards [he] with v hv
  exact sub_eq_zero.mp (enorm_eq_zero.mp hv)

end Joint
end Plancherel
end Curvature.Cartan
