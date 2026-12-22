import Curvature.Initial.BandIsometry.Basic
import Curvature.Initial.BandUpper.Patch

/-!
# Separating opposite coarse patches from the Gram difference

In `st:scalar-assembly:band-isometry-prop`, opposite input pieces
pair to zero above the cutoff. Their outputs must be summed before
taking the absolute value, as required by (P4).
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}
variable {D₁ A₁ L₁ C : ℝ}

def gramError (a : Phase g u R₀) (P : Partitions) (h : Width) (f : D)
    (i j : P.Label h) : ℂ := by
  classical
  exact if P.opposite i.1 j.1 then 0 else
    pair (a.M plus (P.piece h i f)) (a.M plus (P.piece h j f)) -
      ⟪(P.piece h j f).val,(P.piece h i f).val⟫_ℂ

theorem Partitions.opposite_zero (P : Partitions) (hΛ : 1 ≤ Λ)
    (hL : P.valid L) (hcut : P.cutoff L ≤ Λ) {i j : P.Label (width hΛ)}
    (ho : P.opposite i.1 j.1) (f : D) :
    ⟪(P.piece (width hΛ) j f).val,(P.piece (width hΛ) i f).val⟫_ℂ = 0 := by
  by_cases hi : P.piece (width hΛ) i f = 0
  · simp [hi]
  by_cases hj : P.piece (width hΛ) j f = 0
  · simp [hj]
  exact P.piece_orthogonal _ hL (P.opposite_separated hΛ hcut ho hi hj) f

namespace P1
variable (h₁ : P1 a plus Symbol.one.bounded P B D₁)
    (hΛ : 1 ≤ Λ) (hf : f ∈ band Λ B)

open scoped Classical

theorem opposite_sum :
    (∑ z ∈ P.opposites, pair (a.M plus (P.coarse z.1 f)) (a.M plus (P.coarse z.2 f))) =
      ∑ i, ∑ j, if P.opposite i.1 j.1 then
        ⟪h₁.piece hΛ hf j,h₁.piece hΛ hf i⟫_ℂ else 0 := by
  change (∑ z ∈ P.opposites, pair (a.T plus Symbol.one.bounded (P.coarse z.1 f))
    (a.T plus Symbol.one.bounded (P.coarse z.2 f))) = _
  rw [Partitions.opposites,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [Fintype.sum_prod_type (α₁ := Fin P.N)]
  rw [Finset.sum_comm (s := Finset.univ (α := ↥(P.fine (width hΛ)).Z))]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ho : P.opposite s t
  · simp only [ho,if_true,h₁.pair_coarse hΛ hf,← h₁.sum_fine hΛ hf,inner_sum,sum_inner]
  simp only [ho,if_false,Finset.sum_const_zero]

theorem gram_split (hL : P.valid L) (hcut : P.cutoff L ≤ Λ) :
    (‖h₁.whole hΛ hf‖:ℂ)^2 - (‖f.val‖:ℂ)^2 =
      (∑ i, ∑ j, gramError a P (width hΛ) f i j) +
      ∑ z ∈ P.opposites, pair (a.M plus (P.coarse z.1 f)) (a.M plus (P.coarse z.2 f)) := by
  have he : ∑ i, (P.piece (width hΛ) i f).val = f.val := by
    rw [← Submodule.coe_sum,P.sum_piece]
  have hi := gram_sum (fun i => (P.piece (width hΛ) i f).val)
  rw [he] at hi
  rw [← h₁.sum_piece hΛ hf,gram_sum,hi,h₁.opposite_sum hΛ hf,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases ho : P.opposite i.1 j.1
  · rw [gramError,if_pos ho,if_pos ho,P.opposite_zero hΛ hL hcut ho,sub_zero,zero_add]
  rw [gramError,if_neg ho,if_neg ho,add_zero,Phase.M,h₁.pair_piece hΛ hf]

end P1
end Curvature.Initial.ScalarAssembly
