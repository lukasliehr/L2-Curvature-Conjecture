import Curvature.FIO.Coercivity.Model
import Curvature.FIO.Removal
import Curvature.Initial.Inversion

/-!
# Physical hypotheses of the two-row comparison

Lemma 26.11 (`st:fd028-2:coercivity`). The order-zero scalar
bound is on bounded-frequency classes. Each amplitude defect is
estimated on the annular core using the actual H¹ representative
and the Cartesian weak gradient of that representative.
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


def spatial (u : Seed) (σ : Sign) (j : Fin 3) : Amplitude :=
  fun z => ((Inversion.q u σ z j - z.2.val j : ℝ) : ℂ)

def velocity (g : Field) (u : Seed) (σ : Sign) : Amplitude :=
  fun z => ((Inversion.c g u σ z - 1 : ℝ) : ℂ)

def AnnularBound (p : Seed) (b : Amplitude) (t : ℝ) :=
  ∀ f : Dstar, ∃ v : First,
    ⇑(Hs.physical zero_le_one v) =ᵐ[volume] Differentiate.T p b f.val ∧
    ‖Hs.physical zero_le_one v‖ ≤ t * ‖f.val‖ ∧
    ‖(Inversion.Classes.energy v).gradient‖ ≤ t * ‖(r f).val‖

structure Hypotheses (D : Data g gbar u (3/2)) (d : Branch.Data) (τ : ℝ) : Prop where
  profiles : ∀ σ, d.p σ = Inversion.p u σ
  compact : d.K = Metric.closedBall 0 (3/2)
  small : d.κ ≤ (2:ℝ)^(-(12:ℤ))
  scalar : ∀ σ (f : Initial.Bounds.D),
    3/4 * ‖f.val‖^2 ≤ ‖d.regularized σ ⊤ f‖^2 ∧
    ‖d.regularized σ ⊤ f‖^2 ≤ 5/4 * ‖f.val‖^2
  nonneg : 0 ≤ τ
  threshold : τ ≤ 1/128
  spatial_bound : ∀ σ j, AnnularBound (Inversion.p u σ) (spatial u σ j) τ
  velocity_bound : ∀ σ, AnnularBound (Inversion.p u σ) (velocity g u σ) (τ + 1/16)

include D in
theorem spatial_admissible (j : Fin 3) : Inversion.Admissible (spatial u σ j) :=
  Inversion.admissible_of_continuous (Complex.continuous_ofReal.comp
    ((((PiLp.continuous_apply 2 _ j).comp (Inversion.q_smooth D σ).continuous)).sub
      ((PiLp.continuous_apply 2 _ j).comp (continuous_snd.subtype_val))))

include D in
theorem velocity_admissible : Inversion.Admissible (velocity g u σ) :=
  Inversion.admissible_of_continuous (Complex.continuous_ofReal.comp
    ((Inversion.c_smooth D D.physical σ).continuous.sub continuous_const))

def transform : First →ₗ[ℂ] Scalar :=
  frequency.toLinearEquiv.toLinearMap.comp (Hs.physical zero_le_one).toLinearMap

def differentiated : First →ₗ[ℂ] Scalar :=
  frequency.toLinearEquiv.toLinearMap.comp
    (Homogeneous.absolute.toLinearEquiv.toLinearMap.comp Inversion.Classes.energy)

theorem transform_radial (v : First) : Radial (transform v) (differentiated v) :=
  Homogeneous.absolute_H1 v

theorem transform_norm (v : First) : ‖transform v‖ = ‖Hs.physical zero_le_one v‖ :=
  frequency.norm_map _

theorem differentiated_norm (v : First) : ‖differentiated v‖ = ‖(Inversion.Classes.energy v).gradient‖ :=
  (frequency.norm_map (Homogeneous.absolute (Inversion.Classes.energy v))).trans
    (Homogeneous.absolute.norm_map (Inversion.Classes.energy v))

variable {b : Amplitude} {t : ℝ} (hb : Inversion.Admissible b)
    (ht : AnnularBound (Inversion.p u σ) b t)

def output (hb : Inversion.Admissible b) (ht : AnnularBound (Inversion.p u σ) b t) :
    Dstar →ₗ[ℂ] First :=
  Inversion.Classes.linear (Inversion.T D σ hb) fun f =>
    ⟨(ht f).choose,(ht f).choose_spec.1⟩

theorem output_spec (f : Dstar) :
    ⇑(Hs.physical zero_le_one (output D σ hb ht f)) =ᵐ[volume]
        Differentiate.T (Inversion.p u σ) b f.val ∧
    ‖Hs.physical zero_le_one (output D σ hb ht f)‖ ≤ t * ‖f.val‖ ∧
    ‖(Inversion.Classes.energy (output D σ hb ht f)).gradient‖ ≤ t * ‖(r f).val‖ := by
  have he : ⇑(Hs.physical zero_le_one (output D σ hb ht f)) =ᵐ[volume]
      Differentiate.T (Inversion.p u σ) b f.val :=
    Inversion.Classes.linear_value (Inversion.T D σ hb)
      (fun z => ⟨(ht z).choose,(ht z).choose_spec.1⟩) f
  rw [Inversion.Classes.unique he (ht f).choose_spec.1]
  exact (ht f).choose_spec

def error (hb : Inversion.Admissible b) (ht : AnnularBound (Inversion.p u σ) b t) : Error t where
  map := transform.comp (output D σ hb ht)
  derivative f := differentiated (output D σ hb ht f)
  radial f := transform_radial (output D σ hb ht f)
  small f := (transform_norm _).trans_le (output_spec D σ hb ht f).2.1
  small₁ f := (differentiated_norm _).trans_le (output_spec D σ hb ht f).2.2

theorem error_ae (f : Dstar) :
    ⇑(frequency.symm ((error D σ hb ht).map f)) =ᵐ[volume]
      Differentiate.T (Inversion.p u σ) b f.val := by
  change ⇑(frequency.symm (frequency (Hs.physical zero_le_one (output D σ hb ht f)))) =ᵐ[volume] _
  rw [frequency.symm_apply_apply]
  exact (output_spec D σ hb ht f).1

end Curvature.FIO.Coercivity
