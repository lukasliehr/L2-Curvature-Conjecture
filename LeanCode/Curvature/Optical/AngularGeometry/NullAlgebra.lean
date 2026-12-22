import Curvature.Optical.ScreenAlgebra.Fibre
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Algebra of the angular variation of null curvature

The two displayed variations of `st:a16-null-curvature:angular` in an oriented screen
frame, before differentiation. The four slot derivatives are evaluated with the curvature
rows of `st:mainresultpres:retained-null:algebra`. The two length bounds are identities
and estimates for arrays with two screen indices.
-/

open Module
noncomputable section

namespace Curvature.Optical.AngularGeometry.NullCurvature

open Bel (value volume)
open Bel.Null (Index Vector Square axis outgoing incoming vectorSq squareSq J)

local notation "δ" => ScreenAlgebra.delta

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : Basis Slot ℝ V} {F : Tensor V 0 4}

variable [FiniteDimensional ℝ V]

theorem value_smul0 (F : Tensor V 0 4) (c : ℝ) (x y z w : V) :
    value F (c • x) y z w = c * value F x y z w := by
  have he (r : V) : ![r,y,z,w] = Function.update ![0,y,z,w] (0 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he x,MultilinearMap.map_update_smul,smul_eq_mul]

theorem value_smul1 (F : Tensor V 0 4) (c : ℝ) (x y z w : V) :
    value F x (c • y) z w = c * value F x y z w := by
  have he (r : V) : ![x,r,z,w] = Function.update ![x,0,z,w] (1 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he y,MultilinearMap.map_update_smul,smul_eq_mul]

theorem value_smul2 (F : Tensor V 0 4) (c : ℝ) (x y z w : V) :
    value F x y (c • z) w = c * value F x y z w := by
  have he (r : V) : ![x,y,r,w] = Function.update ![x,y,0,w] (2 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he z,MultilinearMap.map_update_smul,smul_eq_mul]

theorem value_smul3 (F : Tensor V 0 4) (c : ℝ) (x y z w : V) :
    value F x y z (c • w) = c * value F x y z w := by
  have he (r : V) : ![x,y,z,r] = Function.update ![x,y,z,0] (3 : Slot) r := by
    funext k
    fin_cases k <;> rfl
  unfold value
  rw [he,he w,MultilinearMap.map_update_smul,smul_eq_mul]

omit [FiniteDimensional ℝ V] in
/-- The screen vector with components `w` in the frame. -/
def vector (b : Basis Slot ℝ V) (w : Vector) : V := w 0 • axis b 0 + w 1 • axis b 1

/-- The four slot derivatives of `R(L,X,L,Y)` in the direction `W`, where `m` contains
the two inner products of `W` with the arguments. -/
def slotsAlpha (F : Tensor V 0 4) (N L W X Y : V) (m n : ℝ) : ℝ :=
  value F W X L Y + value F L X W Y - m * value F L N L Y - n * value F L X L N

/-- The four slot derivatives of `½R(X,L,B,L)` in the direction `W`. -/
def slotsBeta (F : Tensor V 0 4) (N L B W X : V) (m : ℝ) : ℝ :=
  (1/2) * (-(m * value F N L B L) + value F X W B L - value F X L W L + value F X L B W)

/-- The array `2(W_Aβ_C+W_Cβ_A-δ_{AC}W·β)`. -/
def rowAlpha (w β : Vector) (a c : Index) : ℝ :=
  2 * (w a * β c + w c * β a - δ a c * ∑ j, w j * β j)

/-- The array `½(3ρW_A+3σε_{AJ}W_J-α_{AJ}W_J)`. -/
def rowBeta (w : Vector) (ρ σ : ℝ) (α : Square) (a : Index) : ℝ :=
  (1/2) * (3 * ρ * w a + 3 * σ * ∑ j, J a j * w j - ∑ j, α a j * w j)

variable {L : V ≃ₗ[ℝ] Dual ℝ V} {o : Orientation ℝ V Slot}

omit [FiniteDimensional ℝ V] in
private theorem spatial (b : Basis Slot ℝ V) :
    b 3 = (1/2 : ℝ) • (outgoing b - incoming b) := by
  simp only [outgoing,incoming]
  module

theorem normal_first (h : Bel.IsWeyl L F) (b : Basis Slot ℝ V) (c : Index) :
    value F (outgoing b) (b 3) (outgoing b) (axis b c) = -Bel.Null.beta b F c := by
  rw [spatial b,value_smul1,Bel.Null.value_sub1,h.toPairSkew.first_diag,h.exchange,
    h.first (outgoing b),h.second (axis b c)]
  simp only [Bel.Null.beta]
  ring

theorem normal_last (h : Bel.IsWeyl L F) (b : Basis Slot ℝ V) (a : Index) :
    value F (outgoing b) (axis b a) (outgoing b) (b 3) = -Bel.Null.beta b F a := by
  rw [h.exchange,normal_first h]

theorem slotsAlpha_eq (h : Bel.IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (w : Vector) (a c : Index) :
    slotsAlpha F (b 3) (outgoing b) (vector b w) (axis b a) (axis b c) (w a) (w c) =
      rowAlpha w (Bel.Null.beta b F) a c := by
  have hi := (ScreenAlgebra.identities h hb ho).beta
  have h₁ (a c : Index) : value F (vector b w) (axis b a) (outgoing b) (axis b c) =
      w c * Bel.Null.beta b F a - δ a c * ∑ j, w j * Bel.Null.beta b F j := by
    rw [h.second,vector,Bel.Null.value_add0,value_smul0,value_smul0,hi,hi,Fin.sum_univ_two]
    fin_cases a <;> fin_cases c <;> simp only [ScreenAlgebra.delta] <;> norm_num
  have h₂ : value F (outgoing b) (axis b a) (vector b w) (axis b c) =
      w a * Bel.Null.beta b F c - δ c a * ∑ j, w j * Bel.Null.beta b F j := by
    rw [h.exchange,h₁]
  have hd : δ c a = δ a c := by simp only [ScreenAlgebra.delta,eq_comm]
  rw [slotsAlpha,h₁,h₂,normal_first h,normal_last h,rowAlpha,hd]
  ring

theorem slotsBeta_eq (h : Bel.IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (w : Vector) (a : Index) :
    slotsBeta F (b 3) (outgoing b) (incoming b) (vector b w) (axis b a) (w a) =
      rowBeta w (Bel.Null.rho b F) (Bel.Null.sigma b F L o) (Bel.Null.alpha b F) a := by
  have hi := ScreenAlgebra.identities h hb ho
  have h₀ : value F (b 3) (outgoing b) (incoming b) (outgoing b) = -(2 * Bel.Null.rho b F) := by
    rw [spatial b,value_smul0,Bel.Null.value_sub0,h.toPairSkew.first_diag,Bel.Null.rho]
    ring
  have h₁ : value F (axis b a) (vector b w) (incoming b) (outgoing b) =
      2 * Bel.Null.sigma b F L o * ∑ j, J a j * w j := by
    rw [vector,Bel.Null.value_add1,value_smul1,value_smul1,hi.dual,hi.dual,
      ScreenAlgebra.epsilon_eq hb ho,ScreenAlgebra.epsilon_eq hb ho,Fin.sum_univ_two]
    ring
  have h₂ : value F (axis b a) (outgoing b) (vector b w) (outgoing b) =
      ∑ j, Bel.Null.alpha b F a j * w j := by
    have hr (j : Index) : value F (axis b a) (outgoing b) (axis b j) (outgoing b) =
        Bel.Null.alpha b F a j := by
      rw [h.reverse]
      rfl
    rw [vector,Bel.Null.value_add2,value_smul2,value_smul2,hr,hr,Fin.sum_univ_two]
    ring
  have h₃ : value F (axis b a) (outgoing b) (incoming b) (vector b w) =
      Bel.Null.rho b F * w a + Bel.Null.sigma b F L o * ∑ j, J a j * w j := by
    rw [h.exchange,vector,Bel.Null.value_add1,value_smul1,value_smul1,hi.cross,hi.cross,
      ScreenAlgebra.epsilon_eq hb ho,ScreenAlgebra.epsilon_eq hb ho,Fin.sum_univ_two]
    fin_cases a <;> simp [ScreenAlgebra.delta,J] <;> ring
  rw [slotsBeta,h₀,h₁,h₂,h₃,rowBeta]
  ring

/-! ### Lengths of the two arrays -/

theorem rowAlpha_length (w β : Vector) :
    √(squareSq (Matrix.of (rowAlpha w β))) = 2 * √2 * √(vectorSq w) * √(vectorSq β) := by
  have h : squareSq (Matrix.of (rowAlpha w β)) = 2^2 * 2 * vectorSq w * vectorSq β := by
    simp only [squareSq,vectorSq,rowAlpha,ScreenAlgebra.delta,Matrix.of_apply,Fin.sum_univ_two]
    norm_num
    ring
  have hw : 0 ≤ vectorSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]

private theorem length_eq (v : Vector) : √(vectorSq v) = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [vectorSq]

private theorem length_mul (α : Square) (w : Vector) :
    √(vectorSq fun a => ∑ j, α a j * w j) ≤ √(squareSq α) * √(vectorSq w) := by
  have hw : 0 ≤ squareSq α := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hw]
  apply Real.sqrt_le_sqrt
  simp only [vectorSq,squareSq,Fin.sum_univ_two]
  nlinarith [sq_nonneg (α 0 0 * w 1 - α 0 1 * w 0),sq_nonneg (α 1 0 * w 1 - α 1 1 * w 0)]

theorem rowBeta_length (w : Vector) (ρ σ : ℝ) (α : Square) :
    √(vectorSq (rowBeta w ρ σ α)) ≤ 3/2 * √(vectorSq w) * (|ρ| + |σ| + √(squareSq α)) := by
  have he : WithLp.toLp 2 (rowBeta w ρ σ α) =
      (1/2 : ℝ) • ((3*ρ) • WithLp.toLp 2 w + (3*σ) • WithLp.toLp 2 (fun a => ∑ j, J a j * w j) -
        WithLp.toLp 2 (fun a => ∑ j, α a j * w j)) := by
    ext a
    simp [rowBeta]
  have hJ : √(vectorSq fun a => ∑ j, J a j * w j) = √(vectorSq w) := by
    congr 1
    simp only [vectorSq,Fin.sum_univ_two,J]
    simp
    ring
  have h₃ := length_mul α w
  rw [length_eq] at hJ h₃
  rw [length_eq,he,norm_smul,length_eq w]
  rw [length_eq w] at hJ h₃
  generalize WithLp.toLp 2 w = x at *
  generalize WithLp.toLp 2 (fun a => ∑ j, J a j * w j) = y at *
  generalize WithLp.toLp 2 (fun a => ∑ j, α a j * w j) = z at *
  have h₁ := norm_sub_le ((3*ρ) • x + (3*σ) • y) z
  have h₂ := norm_add_le ((3*ρ) • x) ((3*σ) • y)
  rw [norm_smul,norm_smul,hJ] at h₂
  simp only [Real.norm_eq_abs,abs_mul] at h₂ ⊢
  norm_num at h₂ ⊢
  have h₄ : 0 ≤ √(squareSq α) * ‖x‖ := by positivity
  nlinarith

end Curvature.Optical.AngularGeometry.NullCurvature
