import Curvature.Hilbert.Implicit.FixedPoint
import Curvature.Graph.Background.Calculus

/-!
# A rectangle with first derivative control

Lemma 28.11 (`st:graph-b:abstract`). Differentiability is required
only on the open rectangle. The derivative comparison always uses
zero as the second point and imposes no continuity away from zero.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology NNReal
noncomputable section

namespace Curvature.Graph.Rectangle

abbrev Domain (E : Type*) := Hilbert.ImplicitBall.Domain ℝ E
export Hilbert.ImplicitBall (pair Dx Dy)

def openSet (E : Type*) [NormedAddCommGroup E] (a ρ : ℝ) : Set (Domain E) :=
  {z | |z.fst| < a ∧ ‖z.snd‖ < ρ}

theorem openSet_open (E : Type*) [NormedAddCommGroup E] (a ρ : ℝ) :
    IsOpen (openSet E a ρ) :=
  (isOpen_lt (show Continuous (fun z : Domain E => |z.fst|) by fun_prop)
    continuous_const).inter
    (isOpen_lt (show Continuous (fun z : Domain E => ‖z.snd‖) by fun_prop) continuous_const)

theorem openSet_convex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (a ρ : ℝ) :
    Convex ℝ (openSet E a ρ) := by
  let L := (WithLp.prodContinuousLinearEquiv 1 ℝ ℝ E).toLinearEquiv.toLinearMap
  have he : openSet E a ρ = L ⁻¹' (ball 0 a ×ˢ ball 0 ρ) := by
    ext z
    change (|z.fst| < a ∧ ‖z.snd‖ < ρ) ↔ z.fst ∈ ball (0:ℝ) a ∧ z.snd ∈ ball (0:E) ρ
    simp [mem_ball,Real.norm_eq_abs]
  rw [he]
  exact ((convex_ball (0:ℝ) a).prod (convex_ball (0:E) ρ)).linear_preimage L

def radius (ρ C : ℝ) := min (ρ/2) (1/(4*C^2))
def width (a ρ C : ℝ) := min (a/2) (radius ρ C/(2*C^2))

theorem radius_pos {ρ C : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) : 0 < radius ρ C := by
  have hc := zero_lt_one.trans_le hC
  unfold radius
  positivity

theorem width_pos {a ρ C : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hC : 1 ≤ C) :
    0 < width a ρ C := by
  have hc := zero_lt_one.trans_le hC
  have hr := radius_pos hρ hC
  unfold width
  positivity

theorem radius_le (ρ C : ℝ) : radius ρ C ≤ ρ/2 := min_le_left _ _
theorem width_le (a ρ C : ℝ) : width a ρ C ≤ a/2 := min_le_left _ _

theorem clock_lt {t a ρ C : ℝ} (hC : 1 ≤ C) (ht : |t| < width a ρ C) :
    2*C^2*|t| < radius ρ C := by
  have hc := zero_lt_one.trans_le hC
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp (ht.trans_le (min_le_right _ _))

theorem near_half {t u a ρ C : ℝ} (hC : 1 ≤ C) (ht : |t| < width a ρ C)
    (hu : u ≤ radius ρ C) : C * (C * (|t| + u)) ≤ 1/2 := by
  have hc := zero_lt_one.trans_le hC
  have h₁ : |t| ≤ radius ρ C :=
    (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith : 1 ≤ 2*C^2)).trans (clock_lt hC ht).le
  have h₂ : radius ρ C * (4*C^2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he := mul_le_mul_of_nonneg_left (add_le_add h₁ hu) (sq_nonneg C)
  linarith

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Data (a ρ C : ℝ) (F : Domain E → Y) (J : E ≃L[ℝ] Y) : Prop where
  time : 0 < a
  height : 0 < ρ
  one : 1 ≤ C
  diff : DifferentiableOn ℝ F (openSet E a ρ)
  zero : F 0 = 0
  initial : Dy F 0 0 = J.toContinuousLinearMap
  inverse : ‖J.symm.toContinuousLinearMap‖ ≤ C
  bound : ∀ z ∈ openSet E a ρ, ‖fderiv ℝ F z‖ ≤ C
  near : ∀ z ∈ openSet E a ρ, ‖fderiv ℝ F z - fderiv ℝ F 0‖ ≤ C * ‖z‖

namespace Data
open Hilbert.ImplicitBall (horizontal vertical horizontal_le vertical_le)
variable {a ρ C t : ℝ} {u : E} {F : Domain E → Y} {J : E ≃L[ℝ] Y}
    (h : Data a ρ C F J)

include h

theorem positive : 0 < C := zero_lt_one.trans_le h.one
theorem radius_positive : 0 < radius ρ C := radius_pos h.height h.one
theorem width_positive : 0 < width a ρ C := width_pos h.time h.height h.one

theorem inside (ht : |t| < width a ρ C) (hu : ‖u‖ ≤ radius ρ C) :
    pair t u ∈ openSet E a ρ :=
  ⟨ht.trans ((width_le a ρ C).trans_lt (half_lt_self h.time)),
    hu.trans_lt ((radius_le ρ C).trans_lt (half_lt_self h.height))⟩

theorem diff_at (ht : |t| < width a ρ C) (hu : ‖u‖ ≤ radius ρ C) :
    DifferentiableAt ℝ F (pair t u) :=
  h.diff.differentiableAt ((openSet_open ..).mem_nhds (h.inside ht hu))

theorem clock_bound (ht : |t| < width a ρ C) (hu : ‖u‖ ≤ radius ρ C) :
    ‖Dx F t u‖ ≤ C :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) horizontal_le).trans (h.bound _ (h.inside ht hu)))

theorem unknown_bound (ht : |t| < width a ρ C) (hu : ‖u‖ ≤ radius ρ C) :
    ‖J.symm.toContinuousLinearMap.comp (Dy F t u - J.toContinuousLinearMap)‖ ≤ 1/2 := by
  have he : Dy F t u - J.toContinuousLinearMap =
      (fderiv ℝ F (pair t u) - fderiv ℝ F 0).comp (vertical ℝ E) := by
    rw [← h.initial]
    rfl
  rw [he]
  have hb := h.near _ (h.inside ht hu)
  rw [Hilbert.ImplicitBall.pair_norm,Real.norm_eq_abs] at hb
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul h.inverse ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) vertical_le).trans hb))
    (norm_nonneg _) h.positive.le).trans (near_half h.one ht hu)

theorem unknown_inverse [CompleteSpace E] (ht : |t| < width a ρ C) (hu : ‖u‖ ≤ radius ρ C) :
    (Dy F t u).IsInvertible ∧ ‖(Dy F t u).inverse‖ ≤ 2*C := by
  have hn := h.unknown_bound ht hu
  obtain ⟨e,he,hb⟩ := Hilbert.local_inverse J (Dy F t u) (hn.trans_lt (by norm_num))
  refine ⟨⟨e,he⟩,?_⟩
  have hi : (Dy F t u).inverse = e.symm.toContinuousLinearMap := by
    rw [← he]
    apply ContinuousLinearMap.inverse_eq <;> ext x <;> simp
  rw [hi]
  refine hb.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  nlinarith [h.inverse,mul_le_mul_of_nonneg_left hn h.positive.le]

end Data
end Curvature.Graph.Rectangle
