import Curvature.Angular.Arc
import Curvature.Dispersive.Phase.Angular
import Curvature.Optical.Buffer.SlabArray
import Curvature.Sharp.Background.Measures

/-!
# Increments in the angle in `L^q`

For Theorem `st:a19-shear-sector:comparison`. A bound of the derivatives in all unit directions at
all angles in `L^q(μ)` gives the increment for any two angles. One integrates the derivative along
a unit speed short arc, any semicircle for antipodes, and applies Minkowski's inequality.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Comparison

open Angular (Space Sphere planeAt identifyPlane roundAngle sphereVelocity tangentIncl)
open Dispersive (angularD)

section Curve

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The increment of a family of curves in `L^q`. -/
theorem curve_increment {Φ : ℝ → X → E} (hc : ∀ x, ContDiff ℝ 1 fun s => Φ s x)
    (hΦ : ∀ s, Measurable (Φ s)) {μ : Measure X} [SigmaFinite μ] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hq' : q < ⊤) {b : ℝ} (hb : 0 ≤ b) {N : ℝ≥0∞}
    (hN : ∀ s, eLpNorm (fun x => deriv (fun s => Φ s x) s) q μ ≤ N) :
    eLpNorm (fun x => Φ b x - Φ 0 x) q μ ≤ ENNReal.ofReal b * N := by
  have h₁ (x : X) : ‖Φ b x - Φ 0 x‖ₑ ≤ ‖∫⁻ w in Icc 0 b, ‖deriv (fun s => Φ s x) w‖ₑ‖ₑ :=
    enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hc x).contDiffOn hb
  refine (eLpNorm_mono_enorm h₁).trans ((Sharp.Background.minkowski hq hq'
    (f := fun z : X × ℝ => ‖deriv (fun s => Φ s z.1) z.2‖ₑ)
      (Buffer.measurable_curve hc hΦ).enorm).trans ?_)
  refine (lintegral_mono fun s => (eLpNorm_enorm _).trans_le (hN s)).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc,sub_zero,mul_comm]

/-- The velocity of a curve on the sphere as a vector of the plane `ω^⊥`. -/
def velocity (c : ℝ → Sphere) (s : ℝ) : planeAt (c s) := identifyPlane (c s) (sphereVelocity c s)

variable {c : ℝ → Sphere} (hc : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) 1 c)
include hc

theorem velocity_norm (s : ℝ) : ‖velocity c s‖ = ‖deriv (fun s => (c s : Space)) s‖ := by
  rw [← Angular.tangentIncl_velocity hc s]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The derivative along a curve is the differential on the velocity. -/
theorem deriv_along {f : Sphere → E} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,E) 1 f) (s : ℝ) :
    deriv (fun s => f (c s)) s = angularD f (c s) (velocity c s) := by
  rw [velocity,Dispersive.angularD_apply]
  exact Angular.deriv_comp_sphere hc hf s

omit hc

/-- The increment between any two angles from the derivatives in the unit directions. -/
theorem angle_increment {f : X → Sphere → E} (hf : ∀ x, ContMDiff (𝓡 2) 𝓘(ℝ,E) 1 (f x))
    (hm : ∀ θ, Measurable fun x => f x θ) {μ : Measure X} [SigmaFinite μ] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hq' : q < ⊤) {N : ℝ≥0∞} (hN : ∀ θ (ϑ : planeAt θ), ‖ϑ‖ = 1 →
      eLpNorm (fun x => angularD (f x) θ ϑ) q μ ≤ N) (α ν : Sphere) :
    eLpNorm (fun x => f x α - f x ν) q μ ≤
      ENNReal.ofReal (Real.pi/2 * ‖(α : Space) - ν‖) * N := by
  obtain ⟨c,h₀,h₁,hs,hv,-⟩ := Angular.exists_unit_arc ν α
  have hc : ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) 1 c := Angular.sphere_curve_contMDiff (hs.of_le (by simp))
  have h₂ := curve_increment (Φ := fun s x => f x (c s)) (fun x => ((hf x).comp hc).contDiff)
    (fun s => hm (c s)) (μ := μ) hq hq' (Angular.roundAngle_mem ν α).1 (N := N) fun s => by
      simp only [deriv_along hc (hf _) s]
      exact hN (c s) (velocity c s) ((velocity_norm hc s).trans (hv s))
  simp only [h₀,h₁] at h₂
  refine h₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) N)
  have h₃ := Angular.chord_lower ν α
  rw [div_le_iff₀ Real.pi_pos,norm_sub_rev] at h₃
  linarith

end Curve

end Curvature.Optical.MassiveShear.Comparison
