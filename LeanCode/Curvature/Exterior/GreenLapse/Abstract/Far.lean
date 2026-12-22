import Curvature.Exterior.GreenLapse.Abstract.Separated

/-!
# The far part of the Poisson source

For `st:fd094-1:green-lapse`, split the source as an L⁶ᐟ⁵ class.
The zero far mass case needs no normalization. If the mass is
positive, normalize before applying the square estimate so the bound
is linear in the original mass.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Exterior.GreenLapse

open Harmonic (X volumeMeasure)
open Hilbert.ManifoldEnergy (tests SobolevBound)
open Green (Source UnitSource inverse)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {S V r K B : ℝ} {D : Set M} {χ θ : tests M} {q f F : Source hg}
local notation "μ" => volumeMeasure hg

private theorem scale_far (h : SobolevBound hg S) (hV : 0 ≤ V) (hr : 0 < r)
    (hD : MeasurableSet D) (hv : μ D ≤ ENNReal.ofReal (V*r^3))
    (hc : Cutoffs hg D r K χ θ) (hq : UnitSource q)
    (hχq : ∀ᵐ x ∂μ, χ.val x * q x = q x) (hθq : ∀ᵐ x ∂μ, θ.val x * q x = 0)
    (hi : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hs : ∀ᵐ x ∂μ, x ∈ D → f x = 0) :
    (∫ x, f x * (inverse h q).value x ∂μ) ≤
      4*K^2*squareCost S V * ((∫ x, f x ∂μ)/r) := by
  let m := ∫ x, f x ∂μ
  have hm : 0 ≤ m := integral_nonneg_of_ae hn
  rcases hm.eq_or_lt with he|hm
  · have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
    have hu : (fun x => f x * (inverse h q).value x) =ᵐ[μ] 0 := by
      filter_upwards [hz] with x hx using by rw [hx,Pi.zero_apply,zero_mul]
    rw [integral_eq_zero_of_ae hu,show (∫ x, f x ∂μ) = 0 from he.symm,zero_div,mul_zero]
  let p : Source hg := m⁻¹ • f
  have hp : ⇑p =ᵐ[μ] fun x => m⁻¹ * f x := Lp.coeFn_smul _ _
  have hu : UnitSource p := by
    refine ⟨?_,(hi.const_mul m⁻¹).congr hp.symm,?_⟩
    · filter_upwards [hp,hn] with x hx hy
      exact (mul_nonneg (inv_nonneg.mpr hm.le) hy).trans_eq hx.symm
    rw [integral_congr_ae hp,integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  have hv' : ∀ᵐ x ∂μ, x ∈ D → p x = 0 := by
    filter_upwards [hp,hs] with x hx hx' hy using by rw [hx,hx' hy,mul_zero]
  have hb := separated h hV hr hD hv hc hq hu hχq hθq hv'
  have he : (fun x => p x * (inverse h q).value x) =ᵐ[μ]
      fun x => m⁻¹ * (f x * (inverse h q).value x) := by
    filter_upwards [hp] with x hx using by rw [hx,mul_assoc]
  rw [integral_congr_ae he,integral_const_mul,inv_mul_le_iff₀ hm] at hb
  exact hb.trans_eq (by rw [mul_div_assoc',mul_comm m,← mul_div_assoc])

theorem far (h : SobolevBound hg S) (hV : 0 ≤ V) (hr : 0 < r)
    (hD : MeasurableSet D) (hv : μ D ≤ ENNReal.ofReal (V*r^3))
    (hc : Cutoffs hg D r K χ θ) (hq : UnitSource q)
    (hχq : ∀ᵐ x ∂μ, χ.val x * q x = q x) (hθq : ∀ᵐ x ∂μ, θ.val x * q x = 0)
    (hi : Integrable F μ) (hn : ∀ᵐ x ∂μ, 0 ≤ F x) :
    (∫ x in Dᶜ, F x * (inverse h q).value x ∂μ) ≤
      4*K^2*squareCost S V * ((∫ x, F x ∂μ)/r) := by
  let fm := (Lp.memLp F).indicator hD.compl
  let f : Source hg := fm.toLp (Dᶜ.indicator F)
  have he : ⇑f =ᵐ[μ] Dᶜ.indicator F := fm.coeFn_toLp
  have hf : Integrable f μ := (hi.indicator hD.compl).congr he.symm
  have hfn : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ F x ∧ (x ∈ D → f x = 0) := by
    filter_upwards [he,hn] with x hx hx'
    by_cases hz : x ∈ D <;> simp [hx,hz,hx']
  have hb := scale_far h hV hr hD hv hc hq hχq hθq hf
    (hfn.mono fun _ hx => hx.1) (hfn.mono fun _ hx => hx.2.2)
  have hle := integral_mono_ae hf hi (hfn.mono fun _ hx => hx.2.1)
  have heq : (fun x => f x * (inverse h q).value x) =ᵐ[μ]
      Dᶜ.indicator (fun x => F x * (inverse h q).value x) := by
    filter_upwards [he] with x hx
    by_cases hz : x ∈ Dᶜ <;> simp only [hx,indicator,hz,ite_true,ite_false,zero_mul]
  rw [integral_congr_ae heq,integral_indicator hD.compl] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hr.le)
    (by unfold squareCost; positivity))

end Curvature.Exterior.GreenLapse
