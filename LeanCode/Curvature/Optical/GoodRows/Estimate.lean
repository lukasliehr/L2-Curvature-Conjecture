import Curvature.Bel.Null.Flux
import Curvature.Bel.Algebra.Polarization

/-!
# Ordered observer estimates for the good Weyl rows

For `st:first-optical:fixed-k:weyl`, work directly on a Lorentzian
fibre. The frame supplies the positive observer norm. Its orientation
is used both in the null scalar and in the complementary screen row.
-/

open Module
open scoped Real
noncomputable section

namespace Curvature.Optical.GoodRows

open Bel (IsWeyl value entries entries_apply leftDual firstPair firstPair_apply)
open Bel.Null (Index outgoing incoming axis alpha beta betaBar rho sigma squareSq vectorSq
  good contractedSq)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def length (b : Basis Slot ℝ V) (x : V) := √(∑ i, (b.repr x i)^2)

theorem length_sq (b : Basis Slot ℝ V) (x : V) :
    length b x ^ 2 = ∑ i, (b.repr x i)^2 :=
  Real.sq_sqrt (by positivity)

theorem axis_sq (b : Basis Slot ℝ V) (i : Index) : length b (axis b i) ^ 2 = 1 := by
  simp [length_sq,axis,Finsupp.single_apply]

theorem incoming_sq (b : Basis Slot ℝ V) : length b (incoming b) ^ 2 = 2 := by
  norm_num +decide [length_sq,incoming,Fin.sum_univ_four,Finsupp.single_apply]

private theorem linear_sq (b : Basis Slot ℝ V) (f : V →ₗ[ℝ] ℝ) (x : V) :
    f x ^ 2 ≤ length b x ^ 2 * ∑ i, f (b i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => b.repr x i) (fun i => f (b i))
  have he := congrArg f (b.sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [he,← length_sq] at h
  exact h

variable [FiniteDimensional ℝ V] {b : Basis Slot ℝ V} {F : Tensor V 0 4}
    {L : V ≃ₗ[ℝ] Dual ℝ V} (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)

def magnitude (b : Basis Slot ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 4) :=
  √(squareSq (alpha b F)) + √(vectorSq (beta b F)) + |rho b F| +
    |sigma b F L b.orientation| + √(vectorSq (betaBar b F))

theorem magnitude_nonneg (b : Basis Slot ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 4) :
    0 ≤ magnitude b L F := by unfold magnitude; positivity

private theorem squares {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    a + b + e + c^2 + d^2 ≤ (√a + √b + |c| + |d| + √e)^2 := by
  have hh (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x^2 + y^2 ≤ (x+y)^2 := by
    nlinarith only [mul_nonneg hx hy]
  have h₁ := hh √a √b (by positivity) (by positivity)
  have h₂ := hh (√a + √b) |c| (by positivity) (by positivity)
  have h₃ := hh (√a + √b + |c|) |d| (by positivity) (by positivity)
  have h₄ := hh (√a + √b + |c| + |d|) √e (by positivity) (by positivity)
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb] at h₁
  rw [sq_abs] at h₂ h₃
  rw [Real.sq_sqrt he] at h₄
  linarith only [h₁,h₂,h₃,h₄]

theorem good_le (b : Basis Slot ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 4) :
    good b F L b.orientation ≤ magnitude b L F ^ 2 :=
  squares (by unfold squareSq; positivity) (by unfold vectorSq; positivity)
    (by unfold vectorSq; positivity)

include h in
theorem row_sq (b : Basis Slot ℝ V) (X Z Y : V) :
    value F X (outgoing b) Z Y ^ 2 ≤
      length b Z ^ 2 * (length b Y ^ 2 * (length b X ^ 2 * contractedSq (entries b F))) := by
  rw [h.exchange]
  refine (linear_sq b ((firstPair F X (outgoing b)).flip Y) Z).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [contractedSq,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (linear_sq b (firstPair F X (outgoing b) (b i)) Y).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [firstPair_apply,h.exchange]
  refine (linear_sq b ((firstPair F (b i) (b j)).flip (outgoing b)) X).trans_eq ?_
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  change value F (b k) (outgoing b) (b i) (b j) ^ 2 = _
  rw [h.exchange,outgoing,Bel.Null.value_add3,entries_apply,entries_apply]

include h hb

theorem contraction_le : contractedSq (entries b F) ≤ 6 * magnitude b L F ^ 2 := by
  rw [Bel.Null.contraction_flux h hb rfl]
  linarith only [(Bel.Null.flux_bounds h hb rfl).2,good_le b L F]

theorem dual_contraction_le :
    contractedSq (entries b (leftDual L b.orientation F)) ≤ 6 * magnitude b L F ^ 2 := by
  rw [Bel.Null.contraction_flux (h.dual hb rfl) hb rfl,Bel.Null.density,
    Bel.Null.dual_Q h hb rfl]
  exact (Bel.Null.contraction_flux h hb rfl).symm.trans_le (contraction_le h hb)

theorem screen_dual (Z Y : V) :
    value (leftDual L b.orientation F) (b 0) (b 3) Z Y = value F (axis b 0) (axis b 1) Z Y := by
  let D := leftDual L b.orientation F
  have hd := h.dual hb rfl
  have he : firstPair D (b 0) (b 3) = firstPair F (axis b 0) (axis b 1) := by
    refine b.ext fun i => b.ext fun j => ?_
    rw [firstPair_apply,firstPair_apply,show D = _ from rfl,hd.exchange,h.exchange]
    have hh := WeylArray.leftDual_time (h.entries hb).toPairSkew 2 i j
    rw [← Bel.entries_leftDual hb rfl,entries_apply,entries_apply] at hh
    exact hh
  rw [hd.exchange,h.exchange]
  exact DFunLike.congr_fun (DFunLike.congr_fun he Z) Y

theorem screen_row (Z Y : V) :
    value (leftDual L b.orientation F) (incoming b) (outgoing b) Z Y =
      2 * value F (axis b 0) (axis b 1) Z Y := by
  have hd := h.dual hb rfl
  rw [incoming,outgoing,Bel.Null.value_sub0,Bel.Null.value_add1,Bel.Null.value_add1,
    hd.first_diag,hd.first_diag,hd.first (b 3) (b 0),screen_dual h hb]
  ring

omit h hb in
private theorem row_le {W : Tensor V 0 4} (hw : IsWeyl L W) (X Z Y : V)
    {c : ℝ} (hc : 0 ≤ c) (hx : 6 * length b X ^ 2 ≤ c ^ 2)
    (hn : contractedSq (entries b W) ≤ 6 * magnitude b L F ^ 2) :
    |value W X (outgoing b) Z Y| ≤ c * (magnitude b L F * length b Z * length b Y) := by
  have hg := magnitude_nonneg b L F
  apply le_of_sq_le_sq _ (by unfold length; positivity)
  rw [sq_abs]
  refine (row_sq hw b X Z Y).trans ?_
  calc
    _ ≤ length b Z ^ 2 * (length b Y ^ 2 * (length b X ^ 2 * (6 * magnitude b L F ^ 2))) := by
      gcongr
    _ = (6 * length b X ^ 2) * (magnitude b L F * length b Z * length b Y)^2 := by ring
    _ ≤ _ := by
      rw [mul_pow c]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

theorem bound (i : Index) (Z Y : V) :
    |value F (axis b i) (outgoing b) Z Y| +
    |value F (axis b 0) (axis b 1) Z Y| +
    |value F (outgoing b) (incoming b) Z Y| ≤
      8 * magnitude b L F * length b Z * length b Y := by
  have ha := row_le h (axis b i) Z Y (by norm_num : (0:ℝ) ≤ 5/2)
    (by rw [axis_sq]; norm_num) (contraction_le h hb)
  have hc : 6 * length b (incoming b) ^ 2 ≤ ((7:ℝ)/2)^2 := by rw [incoming_sq]; norm_num
  have ht := row_le h (incoming b) Z Y (by norm_num) hc (contraction_le h hb)
  have hs := row_le (h.dual hb rfl) (incoming b) Z Y (by norm_num) hc
    (dual_contraction_le h hb)
  rw [screen_row h hb,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  rw [h.first (outgoing b) (incoming b),abs_neg]
  have hm := magnitude_nonneg b L F
  have hp : 0 ≤ magnitude b L F * length b Z * length b Y := by unfold length; positivity
  linarith only [ha,ht,hs,hp]

end Curvature.Optical.GoodRows
