import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Derivative
import Curvature.Initial.ForcedStrip.VectorTrace.Endomorphism

/-!
# Recovering the full two-tensor from the tangent equation

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Split the
first slot into the actual leaf frame and the unit normal. Only the
two tangent arguments use the differential equation for the vector.
The remaining row is the covector supplied in the data norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open RicciCoordinates (form field)
open Continuity (frame times box length)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH)
open Low (symbolLength vectorSize)
open Sobolev (sum_coord_axis axis)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

open LapseMultipliers (length_sq)
open Elliptic (covOne_sq covTwo_sq frame_sq norm_le_length length_le_norm leaf_length)

namespace Mixed

variable (H : Datum τ CL ε g k F) (h : Fields F g w V T B c ε) (hx : x ∈ F.S w)
local notation "e" => F.leafFrame g w x
local notation "A" => sharp (g x) (T x)

include H hx

theorem tensor_split (T : Ambient → AmbientTensor 0 2) :
    magnitude g T x ^ 2 = (∑ i, length (g x) (sharp (g x) (T x) (e i)) ^ 2) +
      magnitude g (normalForm F g w T) x ^ 2 := by
  have hp := H.ambient.data.positive x
  let L := sharp (g x) (T x)
  have he : length (g x) (L (F.N g w x)) ^ 2 =
      magnitude g (normalForm F g w T) x ^ 2 := by
    rw [← frame_sq hp,magnitude,covOne_sq hp]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· ^ 2) ((sharp_pair hp (T x) (F.N g w x) _).trans
        (normalForm_apply F g w T x _).symm)
  rw [← he,magnitude,covTwo_sq hp]
  simp_rw [length_sq hp]
  exact LapseMultipliers.split H hx ((form (g x)).bilinearComp L L)

include h

theorem tangent_row (i : Fin 2) :
    length (g x) (A (e i)) ≤
      4 * F.vectorPLength g w V x + 144 * magnitude g B x := by
  have ht := F.frame_du w g H.inverse hx i
  have he := leaf_length H hx i
  have hv := Elliptic.vectorD_length_le H hx (e i) ht V
  have hd := (norm_le_length H.ambient x _).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hu := norm_le_length H.ambient x (e i)
  rw [he,mul_one] at hd hu
  have hb := (endo_le H.ambient x (B x) (e i)).trans
    (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) (Norms.length_nonneg _ _)))
  have ha := h.tangent x hx _ ht
  refine (length_le_norm H.ambient x _).trans ?_
  have hh : A (e i) = F.vectorD g w V x (e i) - endo (B x) (e i) :=
    eq_sub_of_add_eq ha.symm
  rw [hh]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add hd hb))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold magnitude
  ring

theorem tensor_bound :
    magnitude g T x ≤ 300 * (magnitude g (normalForm F g w T) x + magnitude g B x +
      F.vectorPLength g w V x) := by
  have hu : 0 ≤ magnitude g (normalForm F g w T) x := Norms.length_nonneg _ _
  have hb : 0 ≤ magnitude g B x := Norms.length_nonneg _ _
  have hd : 0 ≤ F.vectorPLength g w V x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [tensor_split H hx T]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (show 0 ≤ length (g x) (A (e i)) from Real.sqrt_nonneg _)
      (tangent_row H h hx i) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  refine le_trans (add_le_add hh le_rfl) ?_
  nlinarith only [sq_nonneg (magnitude g B x),sq_nonneg (magnitude g (normalForm F g w T) x),
    sq_nonneg (F.vectorPLength g w V x),mul_nonneg hu hb,mul_nonneg hu hd,mul_nonneg hb hd]

end Mixed
end Curvature.Initial.ForcedStrip.VectorTrace
