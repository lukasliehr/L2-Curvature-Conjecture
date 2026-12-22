import Curvature.Initial.SelectedPerturbation

/-!
# Adding the physical correction to the annular velocity

For `st:active-inverse:selected:main`, split the actual integral for
every annular input, including its prescribed integrand at the
origin. Add the two H¹ representatives and use linearity of the
energy derivative in the homogeneous gradient estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedVelocity
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p Dstar Amplitude Admissible section_integrable)
open Differentiate (integrand normalization)
open FIO.Coercivity (velocity AnnularBound differentiated differentiated_norm)
open PhysicalVelocity (correction)
open Sobolev (Hs)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {τ : ℝ} (D : Inversion.Data g h u (3/2))

theorem amplitude (g h : Field) (u : Seed) (σ : Sign) :
    velocity g u σ = velocity h u σ + correction g h u σ := by
  funext z
  simp only [velocity,Pi.add_apply,correction,PhysicalVelocity.speed,Complex.ofReal_sub]
  abel

theorem integral_addition {v : Seed} {b c : Amplitude}
    (hv : Measurable v) (hb : Admissible b) (hc : Admissible c) (f : Dstar) :
    Differentiate.T v (b+c) f.val =
      Differentiate.T v b f.val + Differentiate.T v c f.val := by
  funext x
  rw [Pi.add_apply,Differentiate.T,Differentiate.T,Differentiate.T,
    ← smul_add,← integral_add (section_integrable hv hb f x) (section_integrable hv hc f x)]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hξ : ξ = 0 <;> simp [integrand,hξ,mul_add,add_mul]

theorem annular_add {v : Seed} {b c : Amplitude} {B C : ℝ}
    (hv : Measurable v) (hb : Admissible b) (hc : Admissible c)
    (hu : AnnularBound v b B) (hw : AnnularBound v c C) :
    AnnularBound v (b+c) (B+C) := by
  intro f
  obtain ⟨y,hy,hy₀,hy₁⟩ := hu f
  obtain ⟨z,hz,hz₀,hz₁⟩ := hw f
  refine ⟨y+z,?_,?_,?_⟩
  · rw [integral_addition hv hb hc,map_add]
    exact (Lp.coeFn_add _ _).trans (hy.add hz)
  · rw [map_add,add_mul]
    exact (norm_add_le ..).trans (add_le_add hy₀ hz₀)
  rw [← differentiated_norm,map_add,add_mul]
  exact (norm_add_le ..).trans (add_le_add
    ((differentiated_norm y).trans_le hy₁) ((differentiated_norm z).trans_le hz₁))

include D

theorem auxiliary (σ : Sign) : Admissible (velocity h u σ) :=
  Inversion.admissible_of_continuous (Complex.continuous_ofReal.comp
    ((Inversion.c_smooth D D.background σ).continuous.sub continuous_const))

theorem correction_admissible (σ : Sign) : Admissible (correction g h u σ) :=
  Inversion.admissible_of_continuous (Complex.continuous_ofReal.comp
    ((Inversion.c_smooth D D.physical σ).continuous.sub
      (Inversion.c_smooth D D.background σ).continuous))

theorem total (S : SelectedPerturbation.Result g h u)
    (haux : ∀ σ, AnnularBound (p u σ) (velocity h u σ) τ) :
    ∀ σ, AnnularBound (p u σ) (velocity g u σ) (τ+1/16) := by
  intro σ
  rw [amplitude g h u σ]
  exact annular_add (Inversion.p_smooth D σ).continuous.measurable
    (auxiliary D σ) (correction_admissible D σ) (haux σ) (S.correction σ)

end Curvature.Initial.SelectedVelocity
