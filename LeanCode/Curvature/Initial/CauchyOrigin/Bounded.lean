import Curvature.Initial.CauchyOrigin.Weight

/-!
# Borel representatives in a finite ball

The original coefficients can be singular near zero. The weighted
classes give the second order domain and absolute integrability in
the original variable.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CauchyOrigin
open Angular (Sphere Space)
open CauchyRows (X X₂ scale rep annular annular₂)
open FIO.Spectral (Energy)
open Inversion (Inputs Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Differentiate (radial)
open CauchyRows (rep_measurable rep_recover rep_zero)

def Bounded (R : ℝ) (f : X) := ∀ i, ∀ᵐ ξ ∂volume, R < ‖ξ‖ → rep f i ξ = 0

def coefficient (R : ℝ) (f : X) (i : Fin 2) : Space → ℂ :=
  (closedBall (0:Space) R).indicator (rep f i)

theorem coefficient_measurable (R : ℝ) (f : X) (i : Fin 2) : Measurable (coefficient R f i) :=
  (rep_measurable f i).indicator measurableSet_closedBall

theorem coefficient_zero (R : ℝ) (f : X) (i : Fin 2) : coefficient R f i 0 = 0 := by
  by_cases h : (0:Space) ∈ closedBall (0:Space) R <;> simp [coefficient,h,rep_zero]

theorem coefficient_off (R : ℝ) (f : X) (i : Fin 2) {ξ : Space} (h : R < ‖ξ‖) :
    coefficient R f i ξ = 0 :=
  indicator_of_notMem (fun hx => h.not_ge (mem_closedBall_zero_iff.mp hx)) _

namespace Bounded
variable {R : ℝ} {f : X} (hf : Bounded R f)
include hf

theorem ae (i : Fin 2) : coefficient R f i =ᵐ[volume] rep f i := by
  filter_upwards [hf i] with ξ h
  by_cases hx : R < ‖ξ‖
  · rw [coefficient_off _ _ _ hx,h hx]
  exact indicator_of_mem (mem_closedBall_zero_iff.mpr (le_of_not_gt hx)) _

theorem recover (i : Fin 2) : radial (coefficient R f i) =ᵐ[volume] ⇑(scale f i) := by
  filter_upwards [hf.ae i,rep_recover f i] with ξ h₁ h₂
  rw [radial,h₁,h₂,Complex.real_smul]

theorem radial_mem (i : Fin 2) : MemLp (radial (coefficient R f i)) 2 volume :=
  (Lp.memLp _).ae_eq (hf.recover i).symm

theorem second (i : Fin 2) : MemLp (fun ξ => ‖ξ‖^2 • rep f i ξ) 2 volume := by
  have hh : MemLp (radial (radial (coefficient R f i))) 2 volume :=
    Differentiate.radial_mem (R := R) (hf.radial_mem i) (Differentiate.radial_support
      (.of_forall fun _ h => coefficient_off _ _ _ h))
  exact hh.ae_eq ((hf.ae i).mono fun ξ he => by
    simp only [radial,he,Complex.real_smul,Complex.ofReal_mul,sq,mul_assoc])

theorem order : f ∈ Set.range CauchyRows.value :=
  (CauchyRows.order_iff_mem f).mpr hf.second

omit hf in
theorem low_product (i : Fin 2) :
    inverse R • ⇑(scale f i) =ᵐ[volume] coefficient R f i := by
  filter_upwards [rep_recover f i] with ξ h
  change inverse R ξ • scale f i ξ = coefficient R f i ξ
  by_cases he : ξ ∈ closedBall (0:Space) R
  · rw [inverse,coefficient,indicator_of_mem he,indicator_of_mem he,h]
    by_cases hz : ξ = 0
    · simp [hz,rep_zero]
    exact inv_smul_smul₀ (norm_ne_zero_iff.mpr hz) _
  rw [inverse,coefficient,indicator_of_notMem he,indicator_of_notMem he,zero_smul]

omit hf in
theorem l1_bound (hR : 0 < R) (i : Fin 2) :
    eLpNorm (coefficient R f i) 1 volume ≤ ENNReal.ofReal (√(4*π*R) * ‖scale f i‖) := by
  rw [← eLpNorm_congr_ae (low_product (f := f) (R := R) i),ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← inverse_norm hR,ofReal_norm,Lp.enorm_def]
  exact eLpNorm_smul_le_mul_eLpNorm (Lp.aestronglyMeasurable _) (inverse_mem hR).1

omit hf in
theorem integrable (hR : 0 < R) (i : Fin 2) : Integrable (coefficient R f i) volume :=
  memLp_one_iff_integrable.mp ⟨(coefficient_measurable _ _ _).aestronglyMeasurable,
    (l1_bound (f := f) hR i).trans_lt ENNReal.ofReal_lt_top⟩

theorem l1 (hR : 0 < R) (i : Fin 2) :
    (∫ ξ, ‖rep f i ξ‖) ≤ √(4*π*R) * ‖scale f i‖ := by
  have hh := l1_bound (f := f) hR i
  rw [eLpNorm_congr_ae (hf.ae i),eLpNorm_one_eq_lintegral_enorm] at hh
  rw [integral_norm_eq_lintegral_enorm (rep_measurable f i).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hh

end Bounded
end Curvature.Initial.CauchyOrigin
