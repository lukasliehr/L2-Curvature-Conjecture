import Curvature.Initial.CauchyOrigin.Uniform
import Curvature.Initial.CauchyRows.Bounds

/-!
# The two absolute integral formulas

The coefficients below are the original spectral representatives.
The velocity uses the radius, the physical speed, and the factor
`-i` on the difference of the two branches.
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

open Differentiate (T integrand radial)
open Inversion (p c)
open CauchyRows (cauchy)

def speed (g : Field) (u : Seed) (σ : Sign) : Amplitude :=
  fun z => (c g u σ z : ℂ)

def position (u : Seed) (f : X) :=
  T (p u plus) positionAmplitude (rep f 0) + T (p u minus) positionAmplitude (rep f 1)

def velocity (g : Field) (u : Seed) (f : X) :=
  (-Complex.I) • (T (p u plus) (speed g u plus) (radial (rep f 0)) -
    T (p u minus) (speed g u minus) (radial (rep f 1)))

variable {g gbar : Field} {u : Seed} {R₀ : ℝ} (D : Inversion.Data g gbar u R₀)
    {R : ℝ} {f : X} (hR : 0 < R) (hf : Bounded R f)

def Agrees (U : X →L[ℂ] Energy) : Prop :=
  ∀ a : Inputs, ⇑(U (annular a)).fst.value =ᵐ[volume] (cauchy D a).1 ∧
    ⇑(U (annular a)).snd =ᵐ[volume] (cauchy D a).2

structure Represents (D : Inversion.Data g gbar u R₀) (U : X →L[ℂ] Energy) (f : X) : Prop where
  order : f ∈ Set.range CauchyRows.value
  position_integrable : ∀ (σ : Sign) (i : Fin 2) (x : Space),
    Integrable (integrand (p u σ) positionAmplitude (rep f i) x) volume
  velocity_integrable : ∀ (σ : Sign) (i : Fin 2) (x : Space),
    Integrable (integrand (p u σ) (speed g u σ) (radial (rep f i)) x) volume
  smooth_position : ContDiff ℝ ∞ (position u f)
  smooth_velocity : ContDiff ℝ ∞ (velocity g u f)
  position_ae : ⇑(U f).fst.value =ᵐ[volume] position u f
  velocity_ae : ⇑(U f).snd =ᵐ[volume] velocity g u f

theorem radial_mem (f : X) (i : Fin 2) : MemLp (radial (rep f i)) 2 volume := by
  simpa only [radial,Complex.real_smul] using! CauchyRows.rep_mem f i

theorem entry_rep (n : ℕ) (i : Fin 2) :
    ⇑(entry hf i n).val =ᵐ[volume] cut n (rep f i) :=
  (entry_ae hf i n).trans ((hf.ae i).indicator)

theorem radius_ae (n : ℕ) (i : Fin 2) :
    ⇑(Inversion.radius (entry hf i n)).val =ᵐ[volume] cut n (radial (rep f i)) := by
  rw [← radial_cut]
  filter_upwards [Inversion.radius_ae (entry hf i n),entry_rep hf n i] with ξ he ht
  rw [he,ht,Complex.real_smul,radial]

theorem annular_position (n : ℕ) :
    (cauchy D (sequence hf n)).1 =
      T (p u plus) positionAmplitude (cut n (rep f 0)) +
      T (p u minus) positionAmplitude (cut n (rep f 1)) := by
  rw [CauchyRows.position_eq,Inversion.M_apply,Inversion.M_apply]
  exact congrArg₂ (· + ·) (Differentiate.congr _ _ (entry_rep hf n 0))
    (Differentiate.congr _ _ (entry_rep hf n 1))

theorem annular_velocity (n : ℕ) :
    (cauchy D (sequence hf n)).2 =
      (-Complex.I) • (T (p u plus) (speed g u plus) (cut n (radial (rep f 0))) -
        T (p u minus) (speed g u minus) (cut n (radial (rep f 1)))) := by
  rw [CauchyRows.velocity_eq,Inversion.Q_apply,Inversion.Q_apply]
  exact congrArg ((-Complex.I) • ·) (congrArg₂ (· - ·)
    (Differentiate.congr _ _ (radius_ae hf n 0)) (Differentiate.congr _ _ (radius_ae hf n 1)))

include D hf

theorem velocity_integrable (σ : Sign) (i : Fin 2) (x : Space) :
    Integrable (integrand (p u σ) (speed g u σ) (radial (rep f i)) x) volume :=
  Differentiate.integrable (Inversion.p_smooth D σ).continuous.measurable
    (Inversion.amplitude_smooth D D.physical σ).continuous (radial_mem f i)
    (Differentiate.radial_support (hf i)) x

include hR

theorem position_integrable (σ : Sign) (i : Fin 2) (x : Space) :
    Integrable (integrand (p u σ) positionAmplitude (rep f i) x) volume :=
  integrable (Inversion.p_smooth D σ).continuous.measurable continuous_const
    (CauchyRows.rep_measurable f i) ((Bounded.integrable hR i).congr (hf.ae i)) x

theorem smooth_position : ContDiff ℝ ∞ (position u f) := by
  have he (σ : Sign) (i : Fin 2) : ContDiff ℝ ∞ (T (p u σ) positionAmplitude (rep f i)) :=
    smooth (Inversion.p_smooth D σ) (CauchyRows.rep_measurable f i)
      ((Bounded.integrable hR i).congr (hf.ae i)) (radial_mem f i) (hf i) hR
  exact (he plus 0).add (he minus 1)

theorem smooth_velocity : ContDiff ℝ ∞ (velocity g u f) := by
  have he (σ : Sign) (i : Fin 2) :
      ContDiff ℝ ∞ (T (p u σ) (speed g u σ) (radial (rep f i))) :=
    Differentiate.smooth (Inversion.p_smooth D σ)
      (Inversion.amplitude_smooth D D.physical σ) hR (radial_mem f i)
        (Differentiate.radial_support (hf i))
  exact ((he plus 0).sub (he minus 1)).const_smul (-Complex.I)

theorem uniform_position {K : Set Space} (hk : IsCompact K) :
    TendstoUniformlyOn (fun n => (cauchy D (sequence hf n)).1) (position u f) atTop K := by
  have he (σ : Sign) (i : Fin 2) :
      TendstoUniformlyOn (fun n => T (p u σ) positionAmplitude (cut n (rep f i)))
        (T (p u σ) positionAmplitude (rep f i)) atTop K :=
    uniform (Inversion.p_smooth D σ).continuous.measurable continuous_const
      (CauchyRows.rep_measurable f i) ((Bounded.integrable hR i).congr (hf.ae i)) hk
  simp_rw [annular_position]
  exact (he plus 0).add (he minus 1)

omit hR in
theorem uniform_velocity {K : Set Space} (hk : IsCompact K) :
    TendstoUniformlyOn (fun n => (cauchy D (sequence hf n)).2) (velocity g u f) atTop K := by
  have he (σ : Sign) (i : Fin 2) :
      TendstoUniformlyOn (fun n => T (p u σ) (speed g u σ) (cut n (radial (rep f i))))
        (T (p u σ) (speed g u σ) (radial (rep f i))) atTop K :=
    uniform (Inversion.p_smooth D σ).continuous.measurable
      (Inversion.amplitude_smooth D D.physical σ).continuous
      ((Complex.measurable_ofReal.comp measurable_norm).mul (CauchyRows.rep_measurable f i))
      (Differentiate.cutoff_integrable (radial_mem f i) (Differentiate.radial_support (hf i))) hk
  simp_rw [annular_velocity]
  exact (ContinuousLinearMap.mul ℂ ℂ (-Complex.I)).uniformContinuous.comp_tendstoUniformlyOn
    ((he plus 0).sub (he minus 1))

end Curvature.Initial.CauchyOrigin
