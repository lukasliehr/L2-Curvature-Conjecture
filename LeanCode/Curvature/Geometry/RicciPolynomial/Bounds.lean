import Curvature.Geometry.RicciPolynomial.Degree
import Curvature.Analysis.MatrixEstimates

/-!
# Bounds from the coefficients of the coordinate polynomial

The induction on the bidegree certificate accumulates absolute values
of coefficients. Neither input array is assumed symmetric.
-/

open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates

variable {d : ℕ}

theorem jetNorm_nonneg (H : Jet d) : 0 ≤ jetNorm H := norm_nonneg _

theorem jetNorm_sq (H : Jet d) : jetNorm H ^ 2 = ∑ i, ∑ j, ∑ k, (H i j k) ^ 2 := by
  rw [jetNorm, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => frobenius_norm_sq (H i)

theorem entry_le (B : Mat d) (i j : Fin d) : |B i j| ≤ ‖B‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun a => (B i a)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ a, (B k a)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem jet_le (H : Jet d) (i j k : Fin d) : |H i j k| ≤ jetNorm H :=
  (entry_le (H i) j k).trans (PiLp.norm_apply_le (WithLp.toLp 2 H) i)

theorem norm_le_sum (B : Mat d) : ‖B‖ ≤ ∑ i, ∑ j, |B i j| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [frobenius_norm_sq]
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun j => |B i j|) (fun _ _ => abs_nonneg _)

theorem Bidegree.bound {m n : ℕ} {f : Mat d → Jet d → ℝ} (hf : Bidegree m n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B H, |f B H| ≤ C * ‖B‖^m * jetNorm H^n := by
  induction hf with
  | matrix i j =>
    exact ⟨1,zero_le_one,fun B H => by simpa using entry_le B i j⟩
  | jet i j k =>
    exact ⟨1,zero_le_one,fun B H => by simpa using jet_le H i j k⟩
  | scale c _ ih =>
    obtain ⟨A,hA,h⟩ := ih
    refine ⟨|c| * A, by positivity, fun B H => ?_⟩
    dsimp only
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (h B H) (abs_nonneg c)).trans_eq (by ring)
  | add _ _ h₁ h₂ =>
    obtain ⟨A,hA,ha⟩ := h₁
    obtain ⟨B,hB,hb⟩ := h₂
    exact ⟨A+B, by positivity, fun X Y => (abs_add_le _ _).trans
      ((add_le_add (ha X Y) (hb X Y)).trans_eq (by ring))⟩
  | sub _ _ h₁ h₂ =>
    obtain ⟨A,hA,ha⟩ := h₁
    obtain ⟨B,hB,hb⟩ := h₂
    refine ⟨A+B, by positivity, fun X Y => ?_⟩
    dsimp only
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add (ha X Y) (hb X Y)).trans_eq (by ring)
  | sum _ ih =>
    choose C hc h using ih
    refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hc i, fun X Y => ?_⟩
    dsimp only
    rw [Finset.sum_mul, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i X Y)
  | mul _ _ h₁ h₂ =>
    obtain ⟨A,hA,ha⟩ := h₁
    obtain ⟨B,hB,hb⟩ := h₂
    refine ⟨A*B, by positivity, fun X Y => ?_⟩
    dsimp only
    rw [abs_mul, pow_add, pow_add]
    have := jetNorm_nonneg Y
    exact (mul_le_mul (ha X Y) (hb X Y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Q_bound_exists (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Mat d) (H : Jet d), ‖Q B H‖ ≤ (C/3) * ‖B‖^2 * jetNorm H^2 := by
  choose S hs h using fun i j : Fin d => (Q_degree i j).bound
  let T := ∑ i, ∑ j, S i j
  have ht : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hs i j
  refine ⟨3 * (1 + T), by positivity, fun B H => ?_⟩
  refine (norm_le_sum (Q B H)).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, S i j * ‖B‖^2 * jetNorm H^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j B H
    _ = T * ‖B‖^2 * jetNorm H^2 := by simp only [T, Finset.sum_mul]
    _ ≤ _ := by gcongr; linarith

end Curvature.RicciCoordinates
