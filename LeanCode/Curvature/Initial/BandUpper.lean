import Curvature.Initial.BandUpper.Patch
import Curvature.Initial.ScalarPackets.Energy
import Mathlib.Algebra.Order.Chebyshev

/-!
# Band upper bound from individual patches

Theorem 63.8, `st:scalar-assembly:band-upper-thm`. Only (P1) and
(P2) are used. The result holds for either sign and for arbitrary
finite-dimensional complex targets.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


def Partitions.upper (P : Partitions) (L : ℕ) (D₀ A : ℝ) :=
  √(P.N * (P.neighborCount L * D₀^2 + CK * A))

theorem Partitions.upper_nonneg (P : Partitions) (L : ℕ) (D₀ A : ℝ) :
    0 ≤ P.upper L D₀ A := Real.sqrt_nonneg _

theorem Partitions.neighbor_lower (P : Partitions) (L : ℕ) :
    ((2:ℝ) * L + 1)^2 ≤ P.neighborCount L := by
  unfold neighborCount
  exact_mod_cast le_mul_of_one_le_left (Nat.zero_le _) P.positive

namespace P1

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {σ : Sign}
    {b : Space × Sphere → E} {hb : Bounded b} {P : Partitions} {B D₀ Λ : ℝ}
    (H : P1 a σ hb P B D₀)

variable {A : ℝ} {L : ℕ} (H₂ : P2 a σ hb P B L A) (hΛ : 1 ≤ Λ)

include H₂ in
theorem sum_coarse_sq {f : D} (hf : f ∈ band Λ B) :
    ∑ s, ‖H.coarse hΛ hf s‖ ^ 2 ≤
      (P.neighborCount L * D₀^2 + CK * A) * ‖f.val‖^2 := by
  have hp := CK_pos
  have hA := H₂.nonneg
  have he := Finset.sum_le_sum (s := Finset.univ) fun s _ => H.coarse_sq hΛ hf H₂ s
  rw [← Finset.mul_sum] at he
  refine he.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_right (P.neighbor_lower L) (sq_nonneg _)) le_rfl
  · have hs := P.piece_sq_le (width hΛ) f
    rw [Fintype.sum_prod_type] at hs
    exact hs

include H₂ in
theorem band_upper {f : D} (hf : f ∈ band Λ B) :
    ‖H.whole hΛ hf‖ ≤ P.upper L D₀ A * ‖f.val‖ := by
  have hp := CK_pos
  have hA := H₂.nonneg
  refine le_of_sq_le_sq ?_ (mul_nonneg (P.upper_nonneg ..) (norm_nonneg _))
  rw [Partitions.upper,mul_pow,Real.sq_sqrt (by positivity),← H.sum_coarse hΛ hf,mul_assoc]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hi := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => ‖H.coarse hΛ hf s‖)
  rw [Finset.card_univ,Fintype.card_fin] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (H.sum_coarse_sq H₂ hΛ hf) (by positivity))

include H H₂ hΛ in
theorem extended_upper {f : D} (hf : f ∈ band Λ B) :
    extended (a.T σ hb f) ≤ ENNReal.ofReal (P.upper L D₀ A) * ‖f.val‖ₑ := by
  rw [extended_eq (H.band_mem hΛ hf),← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (P.upper_nonneg ..)]
  exact ENNReal.ofReal_le_ofReal (H.band_upper H₂ hΛ hf)

include H H₂ hΛ in
theorem constant_upper : bandConstant a σ hb Λ B ≤ ENNReal.ofReal (P.upper L D₀ A) :=
  bandConstant_le (fun _ hf => H.extended_upper H₂ hΛ hf)

end P1

end Curvature.Initial.ScalarAssembly
