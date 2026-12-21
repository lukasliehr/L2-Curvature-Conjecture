import Curvature.Parabolic.Fourier.Multiplier

/-!
# Translation and the inhomogeneous Laplacian

Every multiplier acts between the prescribed real orders.
Translation and 1 − Δ have exact isometry identities on both
the complex space and the real subspace.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]

def lambda (ξ : Domain d) : ℝ := 1 + 4*π^2*‖ξ‖^2

def slow (ξ : Domain d) : ℝ := -(4*π^2*‖ξ‖^2)

def offset (h ξ : Domain d) : ℂ := Sobolev.kernel (2*π) h ξ

theorem lambda_eq (ξ : Domain d) : lambda ξ = weight ξ ^ 2 := (Sobolev.weight_sq ξ).symm

theorem lambda_pos (ξ : Domain d) : 0 < lambda ξ := by unfold lambda; positivity

theorem lambda_slow (ξ : Domain d) : lambda ξ = 1 - slow ξ := by
  rw [lambda,slow,sub_neg_eq_add]

theorem lambda_modulus (s : ℝ) (ξ : Domain d) :
    ‖(lambda ξ : ℂ)‖ = weight ξ ^ (s+2-s) := by
  rw [Complex.norm_real,Real.norm_of_nonneg (lambda_pos ξ).le,lambda_eq,
    add_sub_cancel_left,Real.rpow_two]

theorem offset_modulus (s : ℝ) (h ξ : Domain d) :
    ‖offset h ξ‖ = weight ξ ^ (s-s) := by simp [offset]

theorem offset_neg (h ξ : Domain d) : offset h (-ξ) = conj (offset h ξ) := by
  rw [offset,offset,Sobolev.kernel_conj]
  simp [Sobolev.kernel,neg_mul]

theorem slow_multiplier (s : ℝ) (d : ℕ) :
    Multiplier (s+2) s (fun ξ : Domain d => (slow ξ : ℂ)) := by
  refine ⟨by unfold slow; fun_prop,fun ξ => ?_⟩
  rw [← lambda_modulus,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (lambda_pos ξ).le,slow,norm_neg,Real.norm_of_nonneg (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

theorem lambda_multiplier (s : ℝ) (d : ℕ) :
    Multiplier (s+2) s (fun ξ : Domain d => (lambda ξ : ℂ)) :=
  ⟨by unfold lambda; fun_prop,fun ξ => (lambda_modulus s ξ).le⟩

theorem offset_multiplier (s : ℝ) (h : Domain d) :
    Multiplier s s (offset h) :=
  ⟨by unfold offset Sobolev.kernel; fun_prop,fun ξ => (offset_modulus s h ξ).le⟩

def laplace (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  (slow_multiplier s d).op E

def shifted (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  (lambda_multiplier s d).op E

def translate (s : ℝ) (h : Domain d) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  (offset_multiplier s h).op E

def realLaplace (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (slow_multiplier s d).realOp (fun ξ => by rw [Complex.conj_ofReal,slow,slow,norm_neg]) E

def realShifted (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (lambda_multiplier s d).realOp (fun ξ => by rw [Complex.conj_ofReal,lambda,lambda,norm_neg]) E

def realTranslate (s : ℝ) (h : Domain d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :=
  (offset_multiplier s h).realOp (offset_neg h) E

section Complex
variable [InnerProductSpace ℂ E]

theorem laplace_frequency (s : ℝ) (f : Hs (s+2) d E) :
    (laplace s d E f).frequency =ᵐ[volume] fun ξ => slow ξ • f.frequency ξ := by
  simpa only [Complex.coe_smul] using! (slow_multiplier s d).frequency f

theorem shifted_frequency (s : ℝ) (f : Hs (s+2) d E) :
    (shifted s d E f).frequency =ᵐ[volume] fun ξ => lambda ξ • f.frequency ξ := by
  simpa only [Complex.coe_smul] using! (lambda_multiplier s d).frequency f

theorem translate_frequency (s : ℝ) (h : Domain d) (f : Hs s d E) :
    (translate s h E f).frequency =ᵐ[volume] fun ξ => offset h ξ • f.frequency ξ :=
  (offset_multiplier s h).frequency f

theorem laplace_norm_le (s : ℝ) (f : Hs (s+2) d E) :
    ‖laplace s d E f‖ ≤ ‖f‖ := (slow_multiplier s d).norm_apply_le f

theorem shifted_norm (s : ℝ) (f : Hs (s+2) d E) :
    ‖shifted s d E f‖ = ‖f‖ := (lambda_multiplier s d).norm_apply_eq (lambda_modulus s) f

theorem translate_norm (s : ℝ) (h : Domain d) (f : Hs s d E) :
    ‖translate s h E f‖ = ‖f‖ := (offset_multiplier s h).norm_apply_eq (offset_modulus s h) f

theorem shifted_add (s : ℝ) (f : Hs (s+2) d E) :
    shifted s d E f + laplace s d E f = Hs.lower (by linarith : s ≤ s+2) f := by
  apply Hs.frequency_ext
  refine (Hs.frequency_add _ _).trans (EventuallyEq.trans ?_ (Hs.frequency_lower _ f).symm)
  filter_upwards [shifted_frequency s f,laplace_frequency s f] with ξ hξ hξ'
  rw [Pi.add_apply,hξ,hξ',← add_smul,lambda_slow,sub_add_cancel,one_smul]

end Complex

section Real
variable [InnerProductSpace ℝ E]

theorem realLaplace_frequency (s : ℝ) (f : Hs.realSpace (s+2) d E) :
    (realLaplace s d E f).val.frequency =ᵐ[volume] fun ξ => slow ξ • f.val.frequency ξ :=
  laplace_frequency s f.val

theorem realShifted_frequency (s : ℝ) (f : Hs.realSpace (s+2) d E) :
    (realShifted s d E f).val.frequency =ᵐ[volume] fun ξ => lambda ξ • f.val.frequency ξ :=
  shifted_frequency s f.val

theorem realTranslate_frequency (s : ℝ) (h : Domain d) (f : Hs.realSpace s d E) :
    (realTranslate s h E f).val.frequency =ᵐ[volume] fun ξ => offset h ξ • f.val.frequency ξ :=
  translate_frequency s h f.val

theorem realLaplace_norm_le (s : ℝ) (f : Hs.realSpace (s+2) d E) :
    ‖realLaplace s d E f‖ ≤ ‖f‖ := laplace_norm_le s f.val

theorem realShifted_norm (s : ℝ) (f : Hs.realSpace (s+2) d E) :
    ‖realShifted s d E f‖ = ‖f‖ := shifted_norm s f.val

theorem realTranslate_norm (s : ℝ) (h : Domain d) (f : Hs.realSpace s d E) :
    ‖realTranslate s h E f‖ = ‖f‖ := translate_norm s h f.val

theorem realShifted_add (s : ℝ) (f : Hs.realSpace (s+2) d E) :
    realShifted s d E f + realLaplace s d E f = realLower (by linarith : s ≤ s+2) d E f :=
  Subtype.ext (shifted_add s f.val)

end Real
end Curvature.Parabolic
