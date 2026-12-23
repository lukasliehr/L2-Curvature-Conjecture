import Curvature.Terminal.HolderLengths
import Curvature.Terminal.Interpolation.Orders

/-!
# Derivatives of inputs with one common scale

For `st:terminal-all:interpolation`. An input starts at order one or two.
Its derivatives are measured in the four norms used in the product
estimate. The third power norm is interpolated between two and six.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Terminal.Interpolation

open Harmonic (X)
open Sobolev (axis)
open Weighted (unweightedNorm vol)

/-- A smooth real function near the closed ball with starting order `l`. The low norm
is at most `A` and the norm `m` orders higher is at most `A R^{2m}`. -/
structure Input (m : ℕ) (A R ρ : ℝ) (l : ℕ) (u : X → ℝ) : Prop where
  start : l = 1 ∨ l = 2
  smooth : Near ρ u
  low : unweightedNorm (Weighted.ball ρ) l u ≤ ENNReal.ofReal A
  high : unweightedNorm (Weighted.ball ρ) (l+m) u ≤ ENNReal.ofReal (A * R ^ (2*m))

/-- An ordered derivative of length `l-1+b` of some input with starting order `l`. -/
def Derivative (m : ℕ) (A R ρ : ℝ) (b : ℕ) (v : X → ℝ) : Prop :=
  ∃ l u, Input m A R ρ l u ∧ ∃ J : List (Fin 3), J.length = l - 1 + b ∧
    v = Sobolev.directional (J.map axis) u

def stepFactor (m : ℕ) : ℝ := 2 + count (m+2) * stepConstant

def orderConstant (m : ℕ) : ℝ := stepFactor m ^ (m*m)

def factorConstant (m : ℕ) : ℝ := orderConstant m * (1 + sixConstant + supConstant)

theorem stepFactor_ge (m : ℕ) : 2 ≤ stepFactor m :=
  le_add_of_nonneg_right (mul_nonneg (count_nonneg _) stepConstant_nonneg)

theorem orderConstant_ge (m : ℕ) : 1 ≤ orderConstant m :=
  one_le_pow₀ (one_le_two.trans (stepFactor_ge m))

theorem orderConstant_le (m : ℕ) : orderConstant m ≤ factorConstant m :=
  le_mul_of_one_le_right (zero_le_one.trans (orderConstant_ge m))
    (by linarith [sixConstant_nonneg,supConstant_nonneg])

theorem factorConstant_ge (m : ℕ) : 1 ≤ factorConstant m :=
  (orderConstant_ge m).trans (orderConstant_le m)

theorem sixConstant_mul_le (m : ℕ) : sixConstant * orderConstant m ≤ factorConstant m := by
  rw [factorConstant,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [supConstant_nonneg])
    (zero_le_one.trans (orderConstant_ge m))

theorem supConstant_mul_le (m : ℕ) : supConstant * orderConstant m ≤ factorConstant m := by
  rw [factorConstant,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [sixConstant_nonneg])
    (zero_le_one.trans (orderConstant_ge m))

variable {m l b : ℕ} {A R ρ : ℝ} {u v : X → ℝ}

theorem Input.order_le (hA : 0 ≤ A) (hR : 1 ≤ R) (hρ : 1 ≤ ρ) (h : Input m A R ρ l u)
    {i : ℕ} (hi : i ≤ m) : order ρ (l+i) u ≤ orderConstant m * (A * R ^ (2*i)) := by
  have hY : 0 ≤ A * R ^ (2*m) := mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _)
  have hl : l ≤ 2 := by rcases h.start with rfl | rfl <;> norm_num
  have hb := log_convex (m := m) (a := fun i => order ρ (l+i) u) hA hR (stepFactor_ge m)
    (ENNReal.toReal_le_of_le_ofReal hA h.low) (ENNReal.toReal_le_of_le_ofReal hY h.high)
    (fun _ => order_nonneg _ _) (fun i hi => ?_) hi
  · refine hb.trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _)))
    exact pow_le_pow_right₀ (one_le_two.trans (stepFactor_ge m))
      (Nat.mul_le_mul hi (Nat.sub_le m i))
  · have hs := order_step hρ h.smooth (l+i)
    refine hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (order_nonneg _ _)) (order_nonneg _ _))
    exact (mul_le_mul_of_nonneg_right (count_mono (by omega)) stepConstant_nonneg).trans
      (le_add_of_nonneg_left zero_le_two)

theorem Derivative.near (h : Derivative m A R ρ b v) : Near ρ v := by
  obtain ⟨l,u,hu,J,_,rfl⟩ := h
  exact hu.smooth.directional _

theorem Derivative.memLp_two (h : Derivative m A R ρ b v) :
    MemLp v 2 (vol (Weighted.ball ρ)) := (h.near.mem 0).memLp_two

/-- The `H^s` norm of a derivative of length `l-1+b`. -/
theorem Derivative.order_le (hA : 0 ≤ A) (hR : 1 ≤ R) (hρ : 1 ≤ ρ)
    (h : Derivative m A R ρ b v) {s i : ℕ} (hs : s + b ≤ i + 1) (hi : i ≤ m) :
    order ρ s v ≤ orderConstant m * (A * R ^ (2*i)) := by
  obtain ⟨l,u,hu,J,hJ,rfl⟩ := h
  have hl : 1 ≤ l := by rcases hu.start with rfl | rfl <;> norm_num
  exact ((order_word hu.smooth J s).trans (order_mono hu.smooth (by omega))).trans
    (hu.order_le hA hR hρ hi)

section Bounds

variable (hA : 0 ≤ A) (hR : 1 ≤ R) (hρ : 1 ≤ ρ) (h : Derivative m A R ρ b v)
include hA hR hρ h

theorem Derivative.two_le (hb : b ≤ m + 1) :
    (eLpNorm v 2 (vol (Weighted.ball ρ))).toReal ≤ factorConstant m * (A * R ^ (2*(b-1))) := by
  refine ((order_zero h.near).trans (h.order_le hA hR hρ (i := b-1) (by omega) (by omega))).trans ?_
  exact mul_le_mul_of_nonneg_right (orderConstant_le m)
    (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _))

theorem Derivative.six_le (hb : b ≤ m) : MemLp v 6 (vol (Weighted.ball ρ)) ∧
    (eLpNorm v 6 (vol (Weighted.ball ρ))).toReal ≤ factorConstant m * (A * R ^ (2*b)) := by
  obtain ⟨hm,he⟩ := Interpolation.six_le hρ (h.near.mem 1)
  refine ⟨hm,he.trans ((mul_le_mul_of_nonneg_left
    (h.order_le hA hR hρ (s := 1) (i := b) (by omega) hb) sixConstant_nonneg).trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sixConstant_mul_le m)
    (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _))

theorem Derivative.sup_le (hb : b < m) {x : X} (hx : x ∈ Weighted.ball ρ) :
    ‖v x‖ ≤ factorConstant m * (A * R ^ (2*(b+1))) := by
  have he := Interpolation.sup_le hρ (h.near.mem 2) (h.near.smooth 0).continuousOn hx
  refine he.trans ((mul_le_mul_of_nonneg_left
    (h.order_le hA hR hρ (s := 2) (i := b+1) (by omega) hb) supConstant_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (supConstant_mul_le m)
    (mul_nonneg hA (pow_nonneg (zero_le_one.trans hR) _))

/-- Halfway between two and six the exponent of the scale is `2b-1`. -/
theorem Derivative.three_le (hb : b ≤ m) : MemLp v 3 (vol (Weighted.ball ρ)) ∧
    (eLpNorm v 3 (vol (Weighted.ball ρ))).toReal ≤ factorConstant m * (A * R ^ (2*b-1)) := by
  have h₂ := h.two_le hA hR hρ (by omega)
  obtain ⟨hm,h₆⟩ := h.six_le hA hR hρ hb
  obtain ⟨hm₃,h₃⟩ := RicciCoordinates.Difference.three_of_two_six h.memLp_two hm
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hC : 0 ≤ factorConstant m := zero_le_one.trans (factorConstant_ge m)
  refine ⟨hm₃,le_of_sq_le_sq ?_ (by positivity)⟩
  refine h₃.trans ((mul_le_mul h₂ h₆ ENNReal.toReal_nonneg (by positivity)).trans_eq ?_)
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · simp
    ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = k + 1 := ⟨b-1,by omega⟩
    rw [show 2*(k+1)-1 = 2*k+1 by omega,Nat.add_sub_cancel]
    ring

end Bounds

/-- Hölder for a product of two real functions. -/
theorem mul_le_lengths {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f g : Z → ℝ}
    {p q r : ℝ≥0∞} (he : r⁻¹ = p⁻¹ + q⁻¹) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => f x * g x) r μ ∧ (eLpNorm (fun x => f x * g x) r μ).toReal ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  obtain ⟨hm,hb⟩ := Lengths.product he hf hg
  have hn (x : Z) : ‖‖f x‖ * ‖g x‖‖ = ‖f x * g x‖ := by simp
  refine ⟨hm.congr_norm (hf.1.mul hg.1) (Eventually.of_forall hn),?_⟩
  rwa [eLpNorm_congr_norm_ae (Eventually.of_forall hn)] at hb

end Curvature.Terminal.Interpolation
