import Curvature.Initial.BandUpper.Pieces
import Curvature.Initial.ScalarRows

/-!
# Gram bounds for one coarse patch

In Theorem 63.8 (`st:scalar-assembly:band-upper-thm`), use (P1)
for close pairs and (P2) for the other pairs on the same patch.
The Gram entries have the packet convention, linear in the first
argument of the pairing.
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


theorem gram_sum {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (v : ι → V) :
    (‖∑ i, v i‖ : ℂ)^2 = ∑ i, ∑ j, ⟪v j,v i⟫_ℂ := by
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, v i)).symm.trans ?_
  rw [inner_sum]
  simp_rw [sum_inner]

theorem gram_le {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (v : ι → V) :
    ‖∑ i, v i‖^2 ≤ ∑ i, ∑ j, ‖⟪v j,v i⟫_ℂ‖ := by
  have he : ‖(‖∑ i, v i‖ : ℂ)^2‖ = ‖∑ i, v i‖^2 := by
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rw [← he,gram_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

namespace P1

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {σ : Sign}
    {b : Space × Sphere → E} {hb : Bounded b} {P : Partitions} {B D₀ Λ : ℝ}
    (H : P1 a σ hb P B D₀) (hΛ : 1 ≤ Λ) {f : D} (hf : f ∈ band Λ B)

variable {A : ℝ} {L : ℕ} (H₂ : P2 a σ hb P B L A)

include H₂ in
theorem coarse_sq (s : Fin P.N) :
    ‖H.coarse hΛ hf s‖ ^ 2 ≤ (((2:ℝ) * L + 1)^2 * D₀^2 + CK * A) *
      ∑ ν : (P.fine (width hΛ)).Z, ‖(P.piece (width hΛ) (s,ν) f).val‖ ^ 2 := by
  rw [← H.sum_fine hΛ hf s]
  let v (i : (P.fine (width hΛ)).Z) := H.piece hΛ hf (s,i)
  let x (i : (P.fine (width hΛ)).Z) := ‖(P.piece (width hΛ) (s,i) f).val‖
  refine (gram_le v).trans ((P.fine (width hΛ)).single (P.valid_one H₂.valid)
    (sq_nonneg D₀) H₂.nonneg x (fun i j => ⟪v j,v i⟫_ℂ) ?_ ?_)
  · intro i j _
    refine (norm_inner_le_norm (v j) (v i)).trans ?_
    have hj : ‖v j‖ ≤ D₀ * x j := H.piece_norm hΛ hf (s,j)
    have hi : ‖v i‖ ≤ D₀ * x i := H.piece_norm hΛ hf (s,i)
    refine (mul_le_mul hj hi (norm_nonneg _) ((norm_nonneg _).trans hj)).trans_eq ?_
    ring
  · intro i j hsep
    have hh := (H₂.tangent hΛ hf (s,i) (s,j) rfl hsep).bound
    rw [H.pair_piece hΛ hf] at hh
    exact hh

end P1

end Curvature.Initial.ScalarAssembly
