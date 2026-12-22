import Curvature.Initial.ScalarPackets.Support

/-!
# Finite sums of cap outputs in the spatial L² class

Part (P1) supplies integrability. The identities for the operator
on the pointwise representatives descend to their L² classes.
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


theorem toLp_sum {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : D →ₗ[ℂ] (Space → E)) (f : ι → D) {g : D}
    (he : ∑ i, f i = g) (hs : ∀ i, MemLp (T (f i)) 2 volume) (hg : MemLp (T g) 2 volume) :
    ∑ i, (hs i).toLp _ = hg.toLp _ := by
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum _ _).trans (EventuallyEq.trans ?_ hg.coeFn_toLp.symm)
  filter_upwards [ae_all_iff.mpr (fun i => (hs i).coeFn_toLp)] with x hx
  simp only [hx]
  rw [← Finset.sum_apply,← map_sum,he]

namespace P1

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {σ : Sign}
    {b : Space × Sphere → E} {hb : Bounded b} {P : Partitions} {B D₀ Λ : ℝ}
    (H : P1 a σ hb P B D₀) (hΛ : 1 ≤ Λ) {f : D} (hf : f ∈ band Λ B)

def piece (i : P.Label (width hΛ)) := (H.piece_mem hΛ hf i).toLp _
def coarse (s : Fin P.N) := (H.coarse_mem hΛ hf s).toLp _
def whole := (H.band_mem hΛ hf).toLp _

theorem piece_norm (i : P.Label (width hΛ)) :
    ‖H.piece hΛ hf i‖ ≤ D₀ * ‖(P.piece (width hΛ) i f).val‖ := by
  have he := H.piece_bound hΛ hf i
  rw [extended_eq (H.piece_mem hΛ hf i),← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul H.nonneg] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg H.nonneg (norm_nonneg _))).mp he

theorem sum_fine (s : Fin P.N) :
    ∑ ν : (P.fine (width hΛ)).Z, H.piece hΛ hf (s,ν) = H.coarse hΛ hf s :=
  toLp_sum (a.T σ hb) (fun ν => P.piece (width hΛ) (s,ν) f)
    (P.sum_fine _ s f) (fun ν => H.piece_mem hΛ hf (s,ν)) (H.coarse_mem hΛ hf s)

theorem sum_coarse : ∑ s, H.coarse hΛ hf s = H.whole hΛ hf :=
  toLp_sum (a.T σ hb) (fun s => P.coarse s f)
    (P.alpha.sum_cut f) (H.coarse_mem hΛ hf) (H.band_mem hΛ hf)

theorem sum_piece : ∑ i, H.piece hΛ hf i = H.whole hΛ hf :=
  toLp_sum (a.T σ hb) (fun i => P.piece (width hΛ) i f)
    (P.sum_piece _ f) (H.piece_mem hΛ hf) (H.band_mem hΛ hf)

theorem pair_piece (i j : P.Label (width hΛ)) :
    pair (a.T σ hb (P.piece (width hΛ) i f)) (a.T σ hb (P.piece (width hΛ) j f)) =
      ⟪H.piece hΛ hf j,H.piece hΛ hf i⟫_ℂ :=
  pair_eq (H.piece_mem hΛ hf i) (H.piece_mem hΛ hf j)

theorem pair_coarse (s t : Fin P.N) :
    pair (a.T σ hb (P.coarse s f)) (a.T σ hb (P.coarse t f)) =
      ⟪H.coarse hΛ hf t,H.coarse hΛ hf s⟫_ℂ :=
  pair_eq (H.coarse_mem hΛ hf s) (H.coarse_mem hΛ hf t)

end P1

end Curvature.Initial.ScalarAssembly
