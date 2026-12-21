import Curvature.Regional.Atoms.Multiplier
import Curvature.Cartan.Represented
import Curvature.Cartan.Represented.Coarea

/-!
# The scalar factor on one optical face

Lemma `st:fd181-1:regional-atoms`. On the cut interior the four
atoms have one common radial value and one common inverse lapse.
In the coarea integral the face density cancels one factor of that
inverse lapse. Outside the interior the differentiated atoms vanish.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional
open Cartan (ReferenceSlab PhaseFamily Coefficients)
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ} (P : PhaseFamily h C₀ ν)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Fin 4 → M → V) (γ : Γ) (w : Sphere) (q : ℝ → ℂ)

def contracted (p : M) := ∑ i, (P.atom γ w i q p).re • B i p

def nullContraction (p : M) := ∑ i, g p (P.L γ w p) (C.e i p) • B i p

theorem contracted_zero {p : M} (hp : t p ∉ interior (P.cut γ)) :
    contracted P B γ w q p = 0 := by
  simp only [contracted,P.atom_zero γ w _ q hp,Complex.zero_re,zero_smul,Finset.sum_const_zero]

theorem contracted_eq {p : M} (hp : t p ∈ interior (P.cut γ)) :
    contracted P B γ w q p =
      ((Complex.I * q (P.u γ w p)).re * (P.B γ w p)⁻¹) • nullContraction P B γ w p := by
  rw [contracted,nullContraction,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul,P.atom_eq γ w i q hp,Connection.D,P.differential _ _ _ hp,mul_right_comm,
    Complex.re_mul_ofReal,mul_assoc]

private theorem density_bound {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (hb : c⁻¹ ≤ d)
    (z : ℂ) (u : V) :
    ‖((Complex.I * z).re * d⁻¹) • u‖ₑ ^ 2 * ENNReal.ofReal d ≤
      ENNReal.ofReal c * ‖z‖ₑ ^ 2 * ‖u‖ₑ ^ 2 := by
  have he : |(Complex.I * z).re| ≤ ‖z‖ := by
    simpa [norm_mul] using Complex.abs_re_le_norm (Complex.I * z)
  have hi := (inv_le_comm₀ hd hc).mpr hb
  have h : ‖((Complex.I * z).re * d⁻¹) • u‖ ^ 2 * d ≤ c * ‖z‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hd)]
    calc
      _ = d⁻¹ * |(Complex.I * z).re| ^ 2 * ‖u‖ ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hi
        (pow_le_pow_left₀ (abs_nonneg _) he 2) (sq_nonneg _) hc.le) (sq_nonneg _)
  simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_mul (mul_nonneg hc.le (sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal h

theorem contracted_density {p : M} {v : ℝ} (he : P.u γ w p = v) :
    ‖contracted P B γ w q p‖ₑ ^ 2 * ENNReal.ofReal (P.B γ w p) ≤
      ENNReal.ofReal C₀ * ‖q v‖ₑ ^ 2 * ‖nullContraction P B γ w p‖ₑ ^ 2 := by
  by_cases hp : t p ∈ interior (P.cut γ)
  · rw [contracted_eq P B γ w q hp,he]
    exact density_bound (P.positive γ w p hp) (zero_lt_one.trans_le P.one_le)
      (P.bounds _ _ _ hp).1 _ _
  · rw [contracted_zero P B γ w q hp,enorm_zero,zero_pow two_ne_zero,zero_mul]
    exact zero_le

end Curvature.Regional
