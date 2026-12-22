import Curvature.FIO.Coercivity.Kernels
import Curvature.FIO.Coercivity.Position

/-!
# Scalar columns from the physical weak derivative

Lemma 26.11 (`st:fd028-2:coercivity`). The two L² classes in
the weak derivative identity are the ones obtained from the
actual scalar extension and the annular error integral. Fourier
normalization converts the weak derivative to the exact frequency
coordinate, with the factor i on both sides.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open Initial
open Initial.Inversion (Data Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Sobolev (Hs axis)
open Homogeneous (First)

variable {g gbar : Field} {u : Seed} (D : Data g gbar u (3/2)) (σ : Sign)


namespace Hypotheses
variable {D : Data g gbar u (3/2)} {d : Branch.Data} {τ : ℝ} (a : Hypotheses D d τ)

def E (σ : Sign) (j : Fin 3) : Error τ :=
  error D σ (spatial_admissible D σ j) (a.spatial_bound σ j)

def L (σ : Sign) : Error (τ + 1/16) :=
  error D σ (velocity_admissible D σ) (a.velocity_bound σ)

theorem E_ae (σ : Sign) (j : Fin 3) (f : Dstar) :
    ⇑(frequency.symm ((a.E σ j).map f)) =ᵐ[volume]
      Differentiate.T (Inversion.p u σ) (spatial u σ j) f.val :=
  error_ae D σ _ _ f

theorem L_ae (σ : Sign) (f : Dstar) :
    ⇑(frequency.symm ((a.L σ).map f)) =ᵐ[volume]
      Differentiate.T (Inversion.p u σ) (velocity g u σ) f.val :=
  error_ae D σ _ _ f

theorem weak (σ : Sign) (j : Fin 3) (f : Dstar) :
    Sobolev.HasWeakDeriv volume ⊤ [axis j] (d.extension σ ⊤ (r.symm f).val)
      (Complex.I • (d.extension σ ⊤ (angle j f).val + frequency.symm ((a.E σ j).map f)) : Scalar) := by
  have hw := Sobolev.hasWeakDeriv_of_contDiffOn (Ω := ⊤) (μ := volume)
    ((Inversion.M_smooth D σ (r.symm f)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffOn (axis j)
  refine hw.congr (ae_restrict_of_ae (a.extension_ae σ (r.symm f)).symm) (ae_restrict_of_ae ?_)
  let y := d.extension σ ⊤ (angle j f).val
  let z := frequency.symm ((a.E σ j).map f)
  filter_upwards [Lp.coeFn_smul Complex.I (y+z),Lp.coeFn_add y z,a.extension_ae σ (angle j f),
    a.E_ae σ j f] with x hs ha hy hz
  change _ = (Complex.I • (y+z) : Scalar) x
  change y x = _ at hy
  change z x = _ at hz
  rw [spatial_derivative,hs,Pi.smul_apply,ha,Pi.add_apply,hy,hz,smul_eq_mul]

theorem coordinate (σ : Sign) (j : Fin 3) (f : Dstar) :
    cosine j (position D σ f) = F d σ (angle j f).val + (a.E σ j).map f := by
  have hw := Fourier.Normalization.frequency_partial j (a.weak σ j f)
  let y := F d σ (angle j f).val + (a.E σ j).map f
  have hh : ⇑(Complex.I • y : Scalar) =ᵐ[volume] fun ξ =>
      (Complex.I * (ξ j : ℂ)) • F d σ (r.symm f).val ξ := by
    rw [map_smul,map_add,frequency.apply_symm_apply] at hw
    exact hw
  change _ = y
  apply Lp.ext
  filter_upwards [cosine_coord j (a.position_radial σ f),hh,Lp.coeFn_smul Complex.I y]
    with ξ he h₁ h₂
  rw [h₂,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc] at h₁
  exact he.trans (mul_left_cancel₀ Complex.I_ne_zero h₁.symm)

def model (σ : Sign) : Model τ where
  nonneg := a.nonneg
  F := F d σ
  bijective := a.bijective σ
  comparison := a.scalar_full σ
  P := position D σ
  radial := a.radial σ
  E := a.E σ
  L := a.L σ
  coordinate := a.coordinate σ

theorem velocity_ae (σ : Sign) (f : Dstar) :
    ⇑(frequency.symm ((a.model σ).Q f)) =ᵐ[volume] Inversion.Q D σ f := by
  change ⇑(frequency.symm (F d σ f.val + (a.L σ).map f)) =ᵐ[volume] _
  rw [F_apply,map_add,frequency.symm_apply_apply,velocity_integral]
  exact (Lp.coeFn_add _ _).trans ((a.extension_ae σ f).add (a.L_ae σ f))

end Hypotheses
end Curvature.FIO.Coercivity
