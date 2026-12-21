import Curvature.Restart.WeightedTransport.Calculus
import Curvature.Restart.WeightedExterior.Pointwise

/-!
# Uniform bounds for products and their coordinate derivatives

For fixed Λ and M compare functions on the entire collection of
eligible slice points. Hence the constants do not depend on the
particular fields, point, exterior radius, or time. The comparison
is also meaningful on an empty collection.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Transport

structure Sample (Λ M : ℝ) where
  R : ℝ
  g : X → Mat
  k : X → Mat
  n : X → ℝ
  x : X
  slice : Slice R Λ M g k n
  inside : x ∈ exterior R

variable {Λ M : ℝ}

def U (z : Sample Λ M) := u z.g z.k z.x
def W (z : Sample Λ M) := u z.g z.k z.x + v z.n z.x
def E (z : Sample Λ M) := error z.g z.k z.n z.x

theorem U_nonneg (z : Sample Λ M) : 0 ≤ U z := add_nonneg (norm_nonneg _) (norm_nonneg _)
theorem U_le_W (z : Sample Λ M) : U z ≤ W z := le_add_of_nonneg_right (norm_nonneg _)
theorem W_nonneg (z : Sample Λ M) : 0 ≤ W z := (U_nonneg z).trans (U_le_W z)
theorem W_le (z : Sample Λ M) : W z ≤ M := z.slice.pointwise z.inside
theorem depth_nonneg (z : Sample Λ M) : 0 ≤ depth z.g z.k z.n z.x := by
  unfold depth
  positivity
theorem E_eq (z : Sample Λ M) : E z = depth z.g z.k z.n z.x + U z * W z := rfl
theorem E_nonneg (z : Sample Λ M) : 0 ≤ E z :=
  add_nonneg (depth_nonneg z) (mul_nonneg (U_nonneg z) (W_nonneg z))
theorem depth_le (z : Sample Λ M) : depth z.g z.k z.n z.x ≤ E z :=
  le_add_of_nonneg_right (mul_nonneg (U_nonneg z) (W_nonneg z))
theorem product_le (z : Sample Λ M) : U z * W z ≤ E z := le_add_of_nonneg_left (depth_nonneg z)

/-- The constant is chosen before the slice and the point. -/
def Bound {S : Type*} (w f : S → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ z, |f z| ≤ c * w z

namespace Bound

variable {S : Type*} {w a b f g : S → ℝ}

theorem of_le (h : ∀ z, |f z| ≤ w z) : Bound w f :=
  ⟨1,zero_le_one,fun z => (h z).trans_eq (one_mul _).symm⟩

theorem trans (h : Bound a f) (ha : Bound w a) : Bound w f := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,ha⟩ := ha
  exact ⟨c*d,mul_nonneg hc hd,fun z => (h z).trans ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (ha z)) hc).trans_eq (mul_assoc _ _ _).symm)⟩

theorem mono (h : Bound w f) (he : ∀ z, |g z| ≤ |f z|) : Bound w g := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,fun z => (he z).trans (h z)⟩

theorem add (h : Bound w f) (i : Bound w g) : Bound w (fun z => f z + g z) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,i⟩ := i
  exact ⟨c+d,add_nonneg hc hd,fun z => (abs_add_le _ _).trans
    ((add_le_add (h z) (i z)).trans_eq (add_mul _ _ _).symm)⟩

theorem sub (h : Bound w f) (i : Bound w g) : Bound w (fun z => f z - g z) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,i⟩ := i
  exact ⟨c+d,add_nonneg hc hd,fun z => (abs_sub _ _).trans
    ((add_le_add (h z) (i z)).trans_eq (add_mul _ _ _).symm)⟩

theorem scale (c : ℝ) (h : Bound w f) : Bound w (fun z => c * f z) := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨|c| * d,mul_nonneg (abs_nonneg _) hd,fun z => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h z) (abs_nonneg _)

theorem neg (h : Bound w f) : Bound w (fun z => -f z) :=
  h.mono (by intro z; simp)

theorem sum {ι : Type*} [Fintype ι] {F : ι → S → ℝ}
    (h : ∀ i, Bound w (F i)) : Bound w (fun z => ∑ i, F i z) := by
  choose c hc h using h
  refine ⟨∑ i, c i,Finset.sum_nonneg fun i _ => hc i,fun z => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i z)

theorem mul (h : Bound a f) (i : Bound b g) : Bound (fun z => a z * b z) (fun z => f z * g z) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,i⟩ := i
  refine ⟨c*d,mul_nonneg hc hd,fun z => ?_⟩
  rw [abs_mul,mul_mul_mul_comm c d]
  exact mul_le_mul (h z) (i z) (abs_nonneg _) ((abs_nonneg _).trans (h z))

theorem factor (h : Bound a f) (i : Bound b g) (j : Bound w (fun z => a z * b z)) :
    Bound w (fun z => f z * g z) := (h.mul i).trans j

theorem left (h : Bound (fun _ => 1) f) (i : Bound w g) : Bound w (fun z => f z * g z) := by
  simpa only [one_mul] using h.mul i

theorem right (h : Bound w f) (i : Bound (fun _ => 1) g) : Bound w (fun z => f z * g z) := by
  simpa only [mul_one] using h.mul i

theorem congr (h : Bound w f) (e : ∀ z, f z = g z) : Bound w g := (funext e) ▸ h

theorem flip (h : Bound w (fun z => a z * b z)) : Bound w (fun z => b z * a z) :=
  h.congr fun _ => mul_comm _ _

end Bound

theorem first_total : Bound (W (Λ := Λ) (M := M)) U :=
  Bound.of_le fun z => (abs_of_nonneg (U_nonneg z)).trans_le (U_le_W z)

theorem total_uniform : Bound (fun _ : Sample Λ M => 1) W :=
  ⟨|M|,abs_nonneg _,fun z => by
    rw [abs_of_nonneg (W_nonneg z),mul_one]
    exact (W_le z).trans (le_abs_self _)⟩

theorem first_uniform : Bound (fun _ : Sample Λ M => 1) U :=
  first_total.trans total_uniform

theorem product_error : Bound (E (Λ := Λ) (M := M)) (fun z => U z * W z) :=
  Bound.of_le fun z => (abs_of_nonneg (mul_nonneg (U_nonneg z) (W_nonneg z))).trans_le
    (product_le z)

theorem square_error : Bound (E (Λ := Λ) (M := M)) (fun z => U z * U z) :=
  Bound.of_le fun z => (abs_of_nonneg (mul_nonneg (U_nonneg z) (U_nonneg z))).trans_le
    ((mul_le_mul_of_nonneg_left (U_le_W z) (U_nonneg z)).trans (product_le z))

theorem self_one {S : Type*} : Bound (fun _ : S => 1) (fun _ => 1) :=
  Bound.of_le (by intro z; norm_num)
theorem self_first : Bound (U (Λ := Λ) (M := M)) U :=
  Bound.of_le fun z => (abs_of_nonneg (U_nonneg z)).le
theorem self_error : Bound (E (Λ := Λ) (M := M)) E :=
  Bound.of_le fun z => (abs_of_nonneg (E_nonneg z)).le
theorem self_total : Bound (W (Λ := Λ) (M := M)) W :=
  Bound.of_le fun z => (abs_of_nonneg (W_nonneg z)).le

end Transport
end Curvature.Restart.Exterior
