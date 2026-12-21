import Curvature.Initial.Inversion.Integrals.Basic
import Curvature.Initial.Inversion.Integrals.Phase
import Curvature.Fourier.Normalization.Integral

/-!
# The annular position and velocity branches

Definition `st:initial-inversion:setting` (2). The sign acts twice
in the phase and the two radial factors cancel in the exterior.
Use the same inverse Fourier normalization on both branches.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Inversion
open Angular (Sphere)
open Parabolic.Graph (Field)
open Differentiate (integrand unit unit_apply)
open Fourier.Normalization (representative representative_apply)

variable {g gbar : Field} {u : Seed} {R₀ : ℝ} (D : Data g gbar u R₀) (σ : Sign)

def T {b : Amplitude} (hb : Admissible b) : Dstar →ₗ[ℂ] (X → ℂ) :=
  operator (p_smooth D σ).continuous.measurable hb

def M : Dstar →ₗ[ℂ] (X → ℂ) :=
  T D σ (admissible_of_continuous (b := fun _ => 1) continuous_const)

def Q : Dstar →ₗ[ℂ] (X → ℂ) :=
  T D σ (admissible_of_continuous (amplitude_smooth D D.physical σ).continuous)

def Qbar : Dstar →ₗ[ℂ] (X → ℂ) :=
  T D σ (admissible_of_continuous (amplitude_smooth D D.background σ).continuous)

theorem T_apply {b : Amplitude} (hb : Admissible b) (h : Dstar) :
    T D σ hb h = Differentiate.T (p u σ) b h.val := rfl

theorem M_apply (h : Dstar) :
    M D σ h = Differentiate.T (p u σ) (fun _ => 1) h.val := rfl

theorem Q_apply (h : Dstar) :
    Q D σ h = Differentiate.T (p u σ) (fun z => (c g u σ z : ℂ)) h.val := rfl

theorem Qbar_apply (h : Dstar) :
    Qbar D σ h = Differentiate.T (p u σ) (fun z => (c gbar u σ z : ℂ)) h.val := rfl

theorem T_value {b : Amplitude} (hb : Admissible b) (h : Dstar) {f : X → ℂ}
    (hf : f =ᵐ[volume] h.val) :
    (∀ x, Integrable (integrand (p u σ) b f x) volume) ∧
      T D σ hb h = Differentiate.T (p u σ) b f :=
  ⟨(representative_independent (p_smooth D σ).continuous.measurable hb h hf).1,
    Differentiate.congr _ _ hf.symm⟩

theorem inverse_value {v : Seed} (h : Dstar) {x : X} (hx : ∀ w : Sphere, v (x,w) = ⟪x,w.val⟫) :
    Differentiate.T v (fun _ => 1) h.val x = representative 1 (⇑h.val) x := by
  rw [Differentiate.T,Differentiate.normalization,representative_apply,Nat.cast_ofNat]
  apply congrArg ((2*π)^(-(3:ℝ)/2) • ·)
  apply integral_congr_ae
  filter_upwards [supported h] with ξ hξ
  by_cases hz : ξ = 0
  · subst ξ
    simp [integrand,hξ (band h).origin]
  rw [integrand,if_neg hz,hx,unit_apply hz,real_inner_smul_right,
    mul_one,one_mul,smul_eq_mul,mul_assoc Complex.I,← Complex.ofReal_mul,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz),mul_comm Complex.I]

theorem M_exterior (h : Dstar) {x : X} (hx : R₀ ≤ ‖x‖) :
    M D σ h x = representative 1 (⇑h.val) x :=
  inverse_value h (p_exterior D σ hx)

theorem flat_eq (h : Dstar) :
    Differentiate.T flat (fun _ => 1) h.val = representative 1 (⇑h.val) :=
  funext fun _ => inverse_value h fun _ => rfl

end Curvature.Initial.Inversion
