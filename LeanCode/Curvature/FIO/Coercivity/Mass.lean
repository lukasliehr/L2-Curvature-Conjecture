import Curvature.FIO.Coercivity.Inputs

/-!
# Scalar inversion and the annular position

Lemma 26.11 (`st:fd028-2:coercivity`). The upper and lower
estimates extend by density of bounded-frequency classes. On
annuli the inverse-cutoff operator has exactly the physical
phase integral as representative. Its H¹ realization follows
by compact correction of the inverse Fourier representative.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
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


include D in
theorem mass_exists (f : Dstar) :
    ∃ V : First, ⇑(Hs.physical zero_le_one V) =ᵐ[volume] Inversion.M D σ f := by
  obtain ⟨V,_,hV⟩ := Inversion.flat_one f
  exact Inversion.Classes.correction (Inversion.M_smooth D σ f) (Inversion.flat_smooth _)
    (fun _ hx => Inversion.M_exterior D σ f hx) hV

def mass : Dstar →ₗ[ℂ] First :=
  Inversion.Classes.linear (Inversion.M D σ) (mass_exists D σ)

theorem mass_ae (f : Dstar) :
    ⇑(Hs.physical zero_le_one (mass D σ f)) =ᵐ[volume] Inversion.M D σ f :=
  Inversion.Classes.linear_value (Inversion.M D σ) (mass_exists D σ) f

def position : Dstar →ₗ[ℂ] Scalar :=
  differentiated.comp ((mass D σ).comp r.symm.toLinearMap)

def F (d : Branch.Data) (σ : Sign) : Scalar →L[ℂ] Scalar :=
  frequency.toContinuousLinearEquiv.toContinuousLinearMap.comp (d.extension σ ⊤)

theorem F_apply (d : Branch.Data) (σ : Sign) (f : Scalar) :
    F d σ f = frequency (d.extension σ ⊤ f) := rfl

namespace Hypotheses
variable {D : Data g gbar u (3/2)} {d : Branch.Data} {τ : ℝ} (a : Hypotheses D d τ)
include a

theorem bijective (σ : Sign) : Function.Bijective (F d σ) :=
  frequency.bijective.comp (d.actual_inverse σ a.small (fun f => (a.scalar σ f).1)).1

theorem scalar_full (σ : Sign) (f : Scalar) :
    3/4 * ‖f‖^2 ≤ ‖F d σ f‖^2 ∧ ‖F d σ f‖^2 ≤ 5/4 * ‖f‖^2 := by
  rw [F_apply,LinearIsometryEquiv.norm_map]
  have hc := (d.extension σ ⊤).continuous.norm.pow 2
  refine Cubes.domain_dense.induction_on f
    ((isClosed_le (continuous_const.mul (continuous_norm.pow 2)) hc).inter
      (isClosed_le hc (continuous_const.mul (continuous_norm.pow 2)))) ?_
  intro h
  change 3/4 * ‖h.val‖^2 ≤ ‖d.extension σ ⊤ h.val‖^2 ∧
    ‖d.extension σ ⊤ h.val‖^2 ≤ 5/4 * ‖h.val‖^2
  rw [d.extension_eq]
  exact a.scalar σ h

theorem extension_ae (σ : Sign) (f : Dstar) :
    ⇑(d.extension σ ⊤ f.val) =ᵐ[volume] Inversion.M D σ f := by
  have he := d.extension_ae σ ⊤ (Bounds.annular f)
  rw [d.M_uncut,a.profiles σ,Bounds.scalar] at he
  exact he

theorem F_eq (σ : Sign) (f : Dstar) : F d σ f.val = transform (mass D σ f) := by
  have he : d.extension σ ⊤ f.val = Hs.physical zero_le_one (mass D σ f) :=
    Lp.ext ((a.extension_ae σ f).trans (mass_ae D σ f).symm)
  rw [F_apply,he]
  rfl

theorem radial (σ : Sign) (f : Dstar) : Radial (F d σ f.val) (position D σ (r f)) := by
  rw [a.F_eq]
  change Radial _ (differentiated (mass D σ (r.symm (r f))))
  rw [r.symm_apply_apply]
  exact transform_radial _

theorem position_radial (σ : Sign) (f : Dstar) :
    Radial (F d σ (r.symm f).val) (position D σ f) := by
  simpa only [r.apply_symm_apply] using a.radial σ (r.symm f)

end Hypotheses
end Curvature.FIO.Coercivity
