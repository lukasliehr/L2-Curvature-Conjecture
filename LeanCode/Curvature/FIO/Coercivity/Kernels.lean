import Curvature.FIO.Coercivity.Mass

/-!
# Exact annular identities before taking L² classes

Lemma 26.11 (`st:fd028-2:coercivity`). Separate the Cartesian
coordinate and amplitude defect after differentiating the physical
phase. The velocity splits at the level of absolutely convergent
integrals with the same frequency representative.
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

open Differentiate (T unit leading partialX radial integrand normalization)

theorem spatial_apply (u : Seed) (σ : Sign) (j : Fin 3) (z : X × Angular.Sphere) :
    spatial u σ j z = ((partialX j (Inversion.p u σ) z : ℝ) : ℂ) - (z.2.val j : ℂ) := by
  rw [spatial,Inversion.q_entry,Complex.ofReal_sub]
  rfl

theorem leading_integral (j : Fin 3) (f : Dstar) (x : X) :
    T (Inversion.p u σ) (leading (Inversion.p u σ) (fun _ => 1) j)
        (radial (r.symm f).val) x =
      Inversion.M D σ (angle j f) x + T (Inversion.p u σ) (spatial u σ j) f.val x := by
  have hr : radial (r.symm f).val =ᵐ[volume] f.val := by
    have hh := Initial.Inversion.radius_ae (r.symm f)
    change ⇑(r (r.symm f)).val =ᵐ[volume] _ at hh
    rw [r.apply_symm_apply] at hh
    filter_upwards [hh] with ξ he
    rw [he,radial,Complex.real_smul]
  have hp := (Inversion.p_smooth D σ).continuous.measurable
  rw [Inversion.M_apply,Differentiate.congr _ _ hr,T,T,T,← smul_add,← integral_add
    (Inversion.section_integrable hp (b := fun _ => 1) (Inversion.admissible_of_continuous
      continuous_const) (angle j f) x)
    (Inversion.section_integrable hp (spatial_admissible D σ j) f x)]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  have he : ⇑(angle j f).val =ᵐ[volume] fun ξ => (direction j ξ : ℂ) * f.val ξ :=
    cosine_ae _ _
  filter_upwards [he,Measure.ae_ne volume (0:X)] with ξ hξ hz
  have hu : (unit ξ).val j = direction j ξ := by
    rw [Differentiate.unit_apply hz,PiLp.smul_apply,smul_eq_mul,direction]
  simp only [integrand,if_neg hz,leading,hξ,spatial_apply,hu]
  ring

theorem spatial_derivative (j : Fin 3) (f : Dstar) (x : X) :
    fderiv ℝ (Inversion.M D σ (r.symm f)) x (axis j) =
      Complex.I * (Inversion.M D σ (angle j f) x +
        T (Inversion.p u σ) (spatial u σ j) f.val x) := by
  rw [Inversion.M_apply,Differentiate.derivative (Inversion.p_smooth D σ) contMDiff_const
    (Lp.memLp _) (Inversion.bounded _),leading_integral D σ j f]
  have hz : partialX j (fun _ : X × Angular.Sphere => (1:ℂ)) = fun _ => 0 := by
    funext z
    simp [partialX]
  rw [hz]
  simp [T,integrand]

theorem velocity_integral (f : Dstar) :
    Inversion.Q D σ f =
      Inversion.M D σ f + T (Inversion.p u σ) (velocity g u σ) f.val := by
  funext x
  have hp := (Inversion.p_smooth D σ).continuous.measurable
  rw [Inversion.Q_apply,Inversion.M_apply,Pi.add_apply,T,T,T,← smul_add,← integral_add
    (Inversion.section_integrable hp (b := fun _ => 1) (Inversion.admissible_of_continuous
      continuous_const) f x) (Inversion.section_integrable hp (velocity_admissible D σ) f x)]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0:X)] with ξ hz
  simp only [integrand,if_neg hz,velocity,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end Curvature.FIO.Coercivity
