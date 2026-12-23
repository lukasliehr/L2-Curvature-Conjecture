import Curvature.Optical.InitialCap.Expansion.Rebase
import Curvature.Optical.InitialCap.Expansion.Situation
import Curvature.Optical.InitialCap.Expansion.Totals

/-!
# Physical traces on a common cap graph

Lemma `st:fd096-3:expansion`. For a cap input of small size and the solution of the initial lapse
equation with limit one, the physical fields on every level of the phase are bounded by the size.
The constant and the threshold are chosen before the input, the levels and the directions, and
the bounds hold at zero size.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Heat (Profiles)
open Heat.Plane (Comparable)
open CapArea (frame)
open SelectedCartesian (da)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The matrix determines the plane, so the norms on a section do not depend on choices. -/
theorem plane_unique {K : ℝ} {P Q : Comparable K} (h : ∀ y, P.matrix y = Q.matrix y) : P = Q := by
  have hg : P.g = Q.g := funext fun y => by rw [← form_matrix P,← form_matrix Q,h]
  cases P
  cases Q
  cases hg
  rfl

/-- The conclusions of Lemma `st:fd096-3:expansion` for physical fields and a phase of size `η` with
the constant `A`. The comparison of a plane with constant `2` is the bound of the induced metric.
The first pointwise sum contains the trace. -/
structure Expansion (R : Arrays) (u : Seed) (p : Profiles) (A η : ℝ) : Prop where
  regular : ∀ w x, Dx u w x ≠ 0
  metric : ∀ x a : Ambient, 1/2 * ‖a‖^2 ≤ field R.g x a a ∧ field R.g x a a ≤ 2 * ‖a‖^2
  graph : ∀ w v, Nonempty (Section u w v)
  level : ∀ (w : Sphere) (v : ℝ) (Q : Mat 3), Qᵀ * Q = 1 →
    euclideanOperator Q (axis 2) = w.val → ∃ S : Section u w v, S.Q = Q
  lapse : ∀ w x, R.b w x ∈ Icc (1/2:ℝ) (3/2)
  first : ∀ w x, R.firstDefect w x ≤ A * η
  second : ∀ w x, R.normalJet w x ≤ A
  tangent : ∀ (w : Sphere) (v : ℝ) (S : Section u w v) (e : planeAt w) (y : Plane),
    ∃ z, fderiv ℝ S.X y z = R.W w (S.X y) e
  plane : ∀ (w : Sphere) (v : ℝ) (S : Section u w v),
    ∃ P : Comparable 2, ∀ y, P.matrix y = S.gamma R.g y
  norms : ∀ (w : Sphere) (v : ℝ) (S : Section u w v) (P : Comparable 2),
    (∀ y, P.matrix y = S.gamma R.g y) → S.graphNorm R P ≤ ENNReal.ofReal (A * η) ∧
      S.listNorm R P + S.massNorm R P p ≤ ENNReal.ofReal (A * η) ∧
      ∀ e : planeAt w, ‖e‖ = 1 → S.angularNorm R P e ≤ ENNReal.ofReal (A * η)

/-! ## Pointwise bounds -/

section Pointwise
variable {C : Slice} {K η : ℝ} (h : Common C K η) (w : Sphere) (x : Ambient)
include h

theorem common_first : C.arrays.firstDefect w x ≤ 3 * (K * η) := by
  have hs := errors_split C (C.regular h.regular) w x (h.error w x)
  have h₁ : √(∑ a, delta C.b w x (frame w a) ^ 2) = ‖da (C.regular h.regular) w x‖ := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
    rw [Real.norm_eq_abs,sq_abs]
    rfl
  have h₂ : ‖C.N w x + w.val‖ ≤ K * η := by
    rw [normal_defect C (C.regular h.regular),norm_neg]
    exact hs.2.2.1
  change |C.b w x - 1| + √(∑ a, delta C.b w x (frame w a) ^ 2) + |C.tau w x| +
    ‖C.N w x + w.val‖ ≤ _
  rw [h₁]
  linarith [hs.1,h.near w x]

theorem common_lapse (hk : K * η ≤ 1/16) : C.b w x ∈ Icc (1/2:ℝ) (3/2) := by
  have hs := (errors_split C (C.regular h.regular) w x (h.error w x)).1
  have hb := abs_le.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans hs)
  exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

theorem common_second (hk : K * η ≤ 1/16) : C.arrays.normalJet w x ≤ 7 := by
  have hs := errors_split C (C.regular h.regular) w x (h.error w x)
  have hu (a : Fin 2) : ‖frame w a‖ = 1 := (frame w).norm_eq_one a
  have h₁ (a : Fin 2) : ‖C.W w x (frame w a)‖ ≤ 2 := by
    have hd := (first_le C (C.regular h.regular) w x _ (hu a)).trans hs.2.2.2.1
    have ht := norm_sub_le (C.W w x (frame w a) + (frame w a).val) (frame w a).val
    rw [add_sub_cancel_right,Submodule.norm_coe,hu] at ht
    linarith
  have h₂ (a b : Fin 2) : ‖C.normalHessian w x (frame w a) (frame w b)‖ ≤ 2 := by
    have hd := (second_le C (C.regular h.regular) w x _ _ (hu a) (hu b)).trans hs.2.2.2.2.1
    have ht := norm_add_le (C.normalHessian w x (frame w a) (frame w b) -
      ⟪frame w a,frame w b⟫ • w.val) (⟪frame w a,frame w b⟫ • w.val)
    have hi := abs_real_inner_le_norm (frame w a) (frame w b)
    rw [hu,hu,one_mul] at hi
    rw [sub_add_cancel,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs] at ht
    linarith
  have h₃ : √(∑ a, ‖C.W w x (frame w a)‖ ^ 2) ≤ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    have hq (a : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (h₁ a) 2
    rw [Fin.sum_univ_two]
    linarith [hq 0,hq 1]
  have h₄ : √(∑ a, ∑ b, ‖C.normalHessian w x (frame w a) (frame w b)‖ ^ 2) ≤ 2*2 :=
    four_le (T := fun a b => ‖C.normalHessian w x (frame w a) (frame w b)‖) (by norm_num)
      fun a b => (abs_of_nonneg (norm_nonneg _)).trans_le (h₂ a b)
  change √(∑ a, ‖C.W w x (frame w a)‖ ^ 2) +
    √(∑ a, ∑ b, ‖C.normalHessian w x (frame w a) (frame w b)‖ ^ 2) ≤ _
  linarith

theorem common_tangent {v : ℝ} (S : Section C.u w v) (e : planeAt w) (y : Plane) :
    ∃ z, fderiv ℝ S.X y z = C.W w (S.X y) e := by
  have r := C.regular h.regular
  have hw := W_normal C r w (S.X y) e
  refine (S.tangent_range C.seed y _).mpr ?_
  have hd := ((r.phase w).du (mem_univ (S.X y)) (C.W w (S.X y) e))
  change Dx C.u w (S.X y) (C.W w (S.X y) e) = _ at hd
  rw [hd,mul_eq_zero]
  right
  rw [dot_symm C r,bridge_N C r,_root_.map_neg,_root_.neg_apply,neg_eq_zero] at hw
  exact hw

end Pointwise

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Lemma `st:fd096-3:expansion`. -/
theorem expansion (P : Choices p) (q : Profiles) :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ε ≤ P.threshold ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : StripSelection.Frame)
        {n : Ambient → ℝ} (hn : InitialLapse D n), D.d.η.toReal ≤ ε →
          Expansion (slice P D hs B hn.smooth hn.positive).arrays (P.U D hs B) q A
            D.d.η.toReal := by
  obtain ⟨K,ε,U⟩ := constants P
  obtain ⟨δ,hδ,hl⟩ := level_exists P
  obtain ⟨A₁,hA₁,h₁⟩ := U.family.graph_linear
  obtain ⟨A₂,hA₂,h₂⟩ := U.family.list_linear.add (Family.mass_linear U.normal q) U.family.nonneg
  obtain ⟨A₃,hA₃,h₃⟩ := Family.angular_linear U.normal
  have hK := zero_le_one.trans U.one
  refine ⟨7+3*K+A₁+A₂+A₃,min ε δ,by positivity,lt_min U.pos hδ,
    (min_le_left _ _).trans U.below,fun D hs B n hn hε => ?_⟩
  have hη : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have he := hε.trans (min_le_left _ _)
  have hc := U.common D hs B hn.smooth hn.positive he
  have hk : K * D.d.η.toReal ≤ 1/16 := (mul_le_mul_of_nonneg_left he hK).trans U.small
  have hg := hl D hs B (hε.trans (min_le_right _ _))
  have hm {a : ℝ} (ha : a ≤ 7+3*K+A₁+A₂+A₃) :
      ENNReal.ofReal (a * D.d.η.toReal) ≤ ENNReal.ofReal ((7+3*K+A₁+A₂+A₃) * D.d.η.toReal) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hη)
  let s (w : Sphere) (v : ℝ) (S : Section (slice P D hs B hn.smooth hn.positive).u w v)
      (e : planeAt w) (h : ‖e‖ = 1) : Situation P ε :=
    ⟨D,hs,he,B,n,hn,_,rfl,w,v,S,e,h⟩
  have hu (w : Sphere) : ‖frame w 0‖ = 1 := (frame w).norm_eq_one 0
  refine ⟨fun w x => hc.regular x w,fun x a => ?_,hg,fun w v Q ho hv => ?_,
    fun w x => common_lapse hc w x hk,fun w x => (common_first hc w x).trans ?_,
    fun w x => (common_second hc w x hk).trans (by linarith),
    fun w v S e y => common_tangent (C := slice P D hs B hn.smooth hn.positive) hc w S e y,
    fun w v S => ?_,fun w v S R hR => ?_⟩
  · have hf := (form_near (D.h x) a a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((U.metric D x).trans hk) (norm_nonneg a)) (norm_nonneg a))
    rw [real_inner_self_eq_norm_sq] at hf
    have hf' := abs_le.mp hf
    change _ ≤ form (D.h x) a a ∧ form (D.h x) a a ≤ _
    constructor <;> nlinarith [hf'.1,hf'.2,sq_nonneg ‖a‖]
  · obtain ⟨S⟩ := hg w v
    exact S.rebase ho hv
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hη
  · exact ⟨U.family.P (s w v S (frame w 0) (hu w)),U.family.P_matrix (s w v S (frame w 0) (hu w))⟩
  · have hP (e : planeAt w) (h : ‖e‖ = 1) : R = U.family.P (s w v S e h) :=
      plane_unique fun y => (hR y).trans (U.family.P_matrix (s w v S e h) y).symm
    refine ⟨?_,?_,fun e h => ?_⟩
    · rw [hP _ (hu w)]
      exact (h₁ (s w v S _ (hu w))).trans (hm (by linarith))
    · rw [hP _ (hu w)]
      exact (h₂ (s w v S _ (hu w))).trans (hm (by linarith))
    · rw [hP e h]
      exact (h₃ (s w v S e h)).trans (hm (by linarith))

end Curvature.Optical.InitialCap
