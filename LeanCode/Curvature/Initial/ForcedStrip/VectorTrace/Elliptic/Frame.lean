import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm

/-!
# Comparing graph columns with a metric frame

The estimates used in Proposition 49.20 (`st:initial-angular:vector-trace-prop`)
hold on both caps. Each orthonormal tangent vector has uniformly bounded
graph coordinates. Testing against both columns and the normal therefore
controls the full Cartesian norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Elliptic

open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form Mat entry_le)
open Continuity (length frame times box)
open Sobolev (sum_coord_axis axis)

theorem gamma_bounds {G : Mat 2} {ρ : ℝ} (hp : G.PosDef) (hG : ‖G - 1‖ ≤ ρ)
    (hρ : ρ ≤ 1 / 2) (i j : Fin 2) :
    |G⁻¹ i j| ≤ 4 ∧ |G⁻¹ i j - (1 : Mat 2) i j| ≤ 4 * ρ := by
  have he : G⁻¹ - 1 = G⁻¹ * (1 - G) := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')]
  have h : ‖G⁻¹ - 1‖ ≤ ‖G⁻¹‖ * ρ := by
    rw [he]
    exact (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le hG) (norm_nonneg _))
  have h₁ : ‖(1 : Mat 2)‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    norm_num [frobenius_norm_sq,Fin.sum_univ_two,Matrix.one_apply]
  have hi : ‖G⁻¹‖ ≤ 4 := by
    linarith only [h,h₁,norm_le_norm_sub_add G⁻¹ 1,
      mul_le_mul_of_nonneg_left hρ (norm_nonneg G⁻¹)]
  exact ⟨(entry_le _ i j).trans hi,(entry_le (G⁻¹ - 1) i j).trans
    (h.trans (mul_le_mul_of_nonneg_right hi ((norm_nonneg _).trans hG)))⟩

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum T CL ε g k F) {s : ℝ} {x : Ambient}

local notation "X" => F.X w
local notation "N" => F.N g w
local notation "e" => F.leafFrame g w
local notation "P" => F.push w
set_option maxHeartbeats 480000
include H

theorem normal_length (hx : x ∈ F.S w) : length (g x) (N x) = 1 := by
  rw [length,H.inverse.unit H.ambient.data.positive w hx,Real.sqrt_one]

theorem leaf_length (hx : x ∈ F.S w) (i : Fin 2) : length (g x) (e x i) = 1 := by
  rw [length,F.frame_pair H.ambient.data.positive w hx,if_pos rfl,Real.sqrt_one]

theorem column_length (hsmall : CL * ε ≤ 1 / 2) (hs : s ∈ times 2) (y : Plane) (i : Fin 2) :
    length (g (X (s,y))) (P s y (axis i)) ≤ 2 := by
  have h := (entry_le (F.gamma g w s y - 1) i i).trans ((H.low.metric w s hs y).trans hsmall)
  rw [Matrix.sub_apply,Matrix.one_apply,if_pos rfl] at h
  have he : form (F.gamma g w s y) (axis i) (axis i) = F.gamma g w s y i i :=
    RicciCoordinates.form_axis _ i i
  rw [length,F.push_pair w g hs,he,Real.sqrt_le_iff]
  exact ⟨by norm_num,by linarith only [(le_abs_self _).trans h]⟩

theorem leaf_columns (hs : s ∈ times 2) (y : Plane) (i : Fin 2) :
    ∃ c : Fin 2 → ℝ, (∀ j, |c j| ≤ 2) ∧
      e (X (s,y)) i = ∑ j, c j • P s y (axis j) := by
  let z := X (s,y)
  let c := F.foot w (e z i)
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  have hx := F.mem w hz
  have he : P s y c = e z i := by
    have hh := F.push_foot w H.inverse hx _ (F.frame_du w g H.inverse hx i)
    rw [F.u_X w hz,F.foot_X] at hh
    exact hh
  have hc : ‖c‖ ≤ 2 := by
    have h := (Norms.metric_bounds H.ambient hs (H.low.slope_bound w s hs) y c).1
    rw [← F.push_pair w g hs,he,← LapseMultipliers.length_sq (H.ambient.data.positive _),
      leaf_length H hx] at h
    nlinarith
  refine ⟨c,fun j => (PiLp.norm_apply_le c j).trans hc,?_⟩
  exact he.symm.trans (by simpa only [map_sum,map_smul] using
    (congrArg (P s y) (sum_coord_axis c)).symm)

theorem columns_control (hs : s ∈ times 2) (y : Plane) {z : Ambient} {B : ℝ}
    (ht : ∀ i, |form (g (X (s,y))) z (P s y (axis i))| ≤ B)
    (hn : |form (g (X (s,y))) z (N (X (s,y)))| ≤ B) :
    ‖z‖ ≤ 18 * B := by
  have hx := F.mem w (show (s,y) ∈ box 2 from ⟨hs,trivial⟩)
  have hb := (abs_nonneg _).trans hn
  have h (i : Fin 2) :
      ‖form (g (X (s,y))) z (e (X (s,y)) i) • e (X (s,y)) i‖ ≤ 4 * B * 2 := by
    rw [norm_smul,Real.norm_eq_abs]
    have hu := norm_le_length H.ambient (X (s,y)) (e (X (s,y)) i)
    rw [leaf_length H hx,mul_one] at hu
    refine mul_le_mul ?_ hu (norm_nonneg _) (by positivity)
    obtain ⟨c,hc,he⟩ := leaf_columns (w := w) H hs y i
    rw [he,map_sum]
    simp only [map_smul,smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hl := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul (hc j) (ht j) (abs_nonneg _) (by norm_num)
    simp only [abs_mul]
    exact hl.trans_eq (by simp; ring)
  have hu := norm_le_length H.ambient (X (s,y)) (N (X (s,y)))
  rw [normal_length H hx,mul_one] at hu
  conv_lhs => rw [← LapseMultipliers.resolve H hx z]
  refine (norm_add_le ..).trans ((add_le_add (norm_sum_le ..) le_rfl).trans ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add (Finset.sum_le_sum fun i _ => h i)
    (mul_le_mul hn hu (norm_nonneg _) hb)).trans_eq (by simp; ring)

end Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
