import Curvature.Initial.Coercivity.Setting.Length
import Curvature.Fourier.Normalization.Weighted
import Curvature.Sobolev.RealInteger

/-!
# Round tensor norms and Cartesian norms

Definition 66.1(1), `st:initial-bounds:setting`, and Definition 66.4,
`st:fd089-2:graphs`. Use the real components of an array, so a complex
component can be treated as two real ones. The supremum over angular
arguments is over unit tangent vectors at the same direction.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.Bounds
open Angular (Sphere Space planeAt)
open CapArea (Frame frame)
open Sobolev (L2Class Hs)

variable {ι : Type*} [Fintype ι] {j : ℕ} {w : Sphere}
abbrev Components (ι : Type*) (j : ℕ) := ι → Space [×j]→L[ℝ] ℝ

def jets (F : Sphere → EuclideanSpace ℝ ι) (j : ℕ) (w : Sphere) : Components ι j :=
  fun i => Coercivity.jet (fun z => F z i) j w.val

def value (T : Components ι j) (v : Fin j → planeAt w) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => T i fun k => (v k).val)

def length (b : Frame w) (T : Components ι j) :=
  √(∑ i, Coercivity.square b (T i))

theorem length_invariant (b c : Frame w) (T : Components ι j) : length b T = length c T :=
  congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ => Coercivity.square_invariant b c _)

theorem length_sq (b : Frame w) (T : Components ι j) :
    length b T ^ 2 = ∑ a : Fin j → Fin 2, ‖value T (fun k => b (a k))‖^2 := by
  rw [length,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Coercivity.square_nonneg _ _)]
  unfold Coercivity.square
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (EuclideanSpace.real_norm_sq_eq
    (value T fun k => b (a k))).symm

abbrev Units (w : Sphere) (j : ℕ) := {v : Fin j → planeAt w // ∀ i, ‖v i‖ = 1}

instance : Nonempty (Units w j) := ⟨⟨fun _ => frame w 0,fun _ => (frame w).norm_eq_one _⟩⟩

def multilinear (w : Sphere) (T : Components ι j) :=
  ⨆ v : Units w j, ‖value T v.val‖

theorem unit_le (b : Frame w) (T : Components ι j) (v : Units w j) :
    ‖value T v.val‖ ≤ length b T := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := Coercivity.evaluation b (T i) v.val
  simp only [v.property,Finset.prod_const_one,mul_one] at hi
  have he := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,Real.sq_sqrt (Coercivity.square_nonneg _ _)] at he
  exact he

theorem unit_le_multilinear (T : Components ι j) (v : Units w j) :
    ‖value T v.val‖ ≤ multilinear w T :=
  le_ciSup (f := fun z : Units w j => ‖value T z.val‖)
    ⟨length (frame w) T,by rintro _ ⟨u,rfl⟩; exact unit_le (frame w) T u⟩ v

theorem comparison (b : Frame w) (T : Components ι j) :
    multilinear w T ≤ length b T ∧ length b T ≤ √((2:ℝ)^j) * multilinear w T := by
  have hp : 0 ≤ multilinear w T :=
    (norm_nonneg _).trans (unit_le_multilinear T (Classical.arbitrary (Units w j)))
  refine ⟨ciSup_le (unit_le b T),le_of_sq_le_sq ?_ (by positivity)⟩
  rw [length_sq,mul_pow,Real.sq_sqrt (by positivity)]
  have he (a : Fin j → Fin 2) :
      ‖value T (fun k => b (a k))‖^2 ≤ multilinear w T ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (unit_le_multilinear T
      ⟨fun k => b (a k),fun k => b.norm_eq_one _⟩) 2
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ) fun a _ => he a

def Ck (F : Sphere → EuclideanSpace ℝ ι) (k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), ⨆ w, ENNReal.ofReal (multilinear w (jets F j w))

def sup {Y E : Type*} [NormedAddCommGroup E] (F : Y → E) := ⨆ y, ‖F y‖ₑ

def LpX {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (F : Space → E) :=
  eLpNorm F p volume

section Fourier
attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def H1angular (b : Frame w) (F : planeAt w →ₗ[ℝ] Hs 1 3 E) := Current.mapLength b F

theorem H1angular_sq (b : Frame w) (F : planeAt w →ₗ[ℝ] Hs 1 3 E) :
    H1angular b F ^ 2 = ∑ i, ‖F (b i)‖^2 := Current.length_sq _

theorem H1angular_invariant (b c : Frame w) (F : planeAt w →ₗ[ℝ] Hs 1 3 E) :
    H1angular b F = H1angular c F := Current.mapLength_invariant b c F

theorem frequency_invariant (b c : Frame w) (F : Space → planeAt w →ₗ[ℝ] E) (ξ : Space) :
    ∑ i, ‖F ξ (b i)‖^2 = ∑ i, ‖F ξ (c i)‖^2 := by
  have h := congrArg (fun r : ℝ => r^2) (Current.mapLength_invariant b c (F ξ))
  simpa only [Current.mapLength,Current.length_sq] using h

variable [CompleteSpace E]

def Hx (r : ℝ) (f : L2Class 3 E) :=
  eLpNorm (fun ξ => (1 + ‖ξ‖^2)^(r/2) • Fourier.Normalization.frequency f ξ) 2 volume

theorem Hx_sq (r : ℝ) (f : L2Class 3 E) :
    Hx r f ^ 2 = ∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^r) * ‖Fourier.Normalization.frequency f ξ‖ₑ^2 := by
  unfold Hx
  have h : eLpNorm (fun ξ => (1 + ‖ξ‖^2)^(r/2) • Fourier.Normalization.frequency f ξ) 2 volume ^ 2 =
      ∫⁻ ξ, ‖(1+‖ξ‖^2)^(r/2) • Fourier.Normalization.frequency f ξ‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := fun ξ =>
      (1+‖ξ‖^2)^(r/2) • Fourier.Normalization.frequency f ξ) (μ := volume) (p := 2) two_ne_zero
  rw [h]
  refine lintegral_congr fun ξ => ?_
  rw [enorm_smul,mul_pow,← ofReal_norm,Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity),← Real.rpow_mul_natCast (by positivity)]
  norm_num

end Fourier

def HxReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (r : ℝ) (f : L2Class 3 E) := Hx r (Sobolev.embedL2 f)

end Curvature.Initial.Bounds
