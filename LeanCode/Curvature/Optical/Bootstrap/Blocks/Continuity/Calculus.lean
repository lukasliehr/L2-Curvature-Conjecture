import Curvature.Optical.Bootstrap.Blocks.Continuity.Resolvent

/-!
# Continuous calculus on the moving leaves

For `st:fd112-2:blocks`, the component and inverse component maps
each cost at most the square root of the metric comparison constant.
Thus the Bernstein approximants converge uniformly on a continuous
input path over a compact parameter space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.MovingForm

open Sharp.Frame (Leaf)
open Heat (Symbol Y coord)
open Heat.Parameter (Joint Lists S op op_apply)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {I : Type*} [TopologicalSpace I] {K : ℝ} {r : ℕ} (P : Leaf K)

theorem read_bound (x : ((P.bundle r).realForm P.P).ambient.fixed) :
    ‖S P r x‖ ≤ √K * ‖x‖ :=
  (P.read_bound r ((P.realIso r).symm x)).trans_eq (congrArg (√K * ·)
    ((P.realIso r).symm.norm_map _))

theorem unread_bound (u : Lists r) : ‖(S P r).symm u‖ ≤ √K * ‖u‖ :=
  ((P.realIso r).norm_map ((P.read r).symm u)).trans_le (P.unread_bound r _)

theorem op_bound (g : Symbol) (u : Lists r) :
    ‖op P r g u‖ ≤ ‖g‖ * (K * ‖u‖) := by
  rw [op_apply]
  have hi := (((P.bundle r).realForm P.P).op g).le_of_opNorm_le
    (((P.bundle r).realForm P.P).norm_op_le g) ((S P r).symm u)
  have he := hi.trans (mul_le_mul_of_nonneg_left (unread_bound P u) (norm_nonneg _))
  refine (read_bound P _).trans ((mul_le_mul_of_nonneg_left he
    (Real.sqrt_nonneg _)).trans_eq ?_)
  calc
    _ = ‖g‖ * ((√K)^2 * ‖u‖) := by ring
    _ = _ := by rw [Real.sq_sqrt P.P.pos.le]

variable {L : I → Leaf K} (h : Joint (K := fun _ => K) (M := fun _ => ENNReal.ofReal K) L)

include h in
theorem polynomial (p : Polynomial ℝ) :
    ∀ {w : I → Lists r}, Continuous w →
      Continuous (fun t => op (L t) r (p.toContinuousMapOn Y) (w t)) := by
  let B := Polynomial.toContinuousMapOnAlgHom (R := ℝ) Y
  change ∀ {w : I → Lists r}, Continuous w →
    Continuous (fun t => op (L t) r (B p) (w t))
  induction p using Polynomial.induction_on with
  | C a =>
    intro w hw
    have he : Polynomial.C a = a • (1 : Polynomial ℝ) := by
      rw [← Algebra.algebraMap_eq_smul_one]; rfl
    simp only [he,map_smul,map_one]
    exact hw.const_smul a
  | add p q hp hq =>
    intro w hw
    simp only [map_add,add_apply]
    exact (hp hw).add (hq hw)
  | monomial n a ih =>
    intro w hw
    have he : B Polynomial.X = coord := Polynomial.toContinuousMapOn_X_eq_restrict_id Y
    rw [pow_succ,← mul_assoc,map_mul,he]
    simp only [map_mul] at ih ⊢
    exact ih (resolvent h hw)

include h in
theorem calculus [CompactSpace I] (g : Symbol) {u : I → Lists r} (hu : Continuous u) :
    Continuous (fun t => op (L t) r g (u t)) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have he := (Heat.Bernstein.norm_error g).mul_const (K * B)
  rw [zero_mul] at he
  refine continuous_limit (fun n => polynomial h (Heat.Bernstein.polynomial n g) hu) he ?_
  intro n t
  rw [norm_sub_rev,← sub_apply,← map_sub]
  exact (op_bound (L t) _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hB t (mem_univ t)) (L t).P.pos.le) (norm_nonneg _))

end Curvature.Optical.Massive.MovingForm
