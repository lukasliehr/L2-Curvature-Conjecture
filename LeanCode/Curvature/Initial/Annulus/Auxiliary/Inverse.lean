import Curvature.Initial.Annulus.Auxiliary.Words
import Curvature.Initial.Annulus.Auxiliary.Result
import Curvature.Calculus.MatrixBounds
import Curvature.Weighted.MatrixInverse
import Curvature.Parabolic.GraphCoefficients.Inverse

/-!
# Inverse and trace-projection estimates on the shell

Lemma 46.3(5), `st:initial-defects:aux`. The bound on the inverse is
obtained by differentiating once, then applying the product estimate
at the preceding order. The projection retains one factor of the
cutoff second field.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
set_option synthInstance.maxSize 1024
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat coord)
open Extension.Classical (project)

def matMul := ContinuousLinearMap.mul ℝ (Mat 3)
def scale := ContinuousLinearMap.lsmul ℝ (E := Mat 3) ℝ
def pairing : Mat 3 →L[ℝ] Mat 3 →L[ℝ] ℝ :=
  ∑ i, ∑ j, (coord i j).smulRight (coord i j)

theorem pairing_apply (U V : Mat 3) : pairing U V = ∑ i, ∑ j, U i j * V i j := by
  simp only [pairing,sum_apply,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul]
  rfl

def inverseCost (a : ℝ) : ℕ → ℝ
  | 0 => 4
  | m+1 => 4 + 2^m * ‖matMul‖ * (2^m * ‖matMul‖ * inverseCost a m * a) * inverseCost a m

theorem inverse_le {g k : Field} (h : Parabolic.Continuation.Data 1 (1/2) 2 g k)
    (x : Ambient) : ‖(g x)⁻¹‖ ≤ 4 := by
  have hh := Parabolic.Graph.op_inverse (h.positive x) h.lower_pos (fun v => (h.bounds x v).1)
  refine (MatrixBounds.frobenius_le _).trans ?_
  have h₃ : Real.sqrt (3:ℕ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
  exact (mul_le_mul h₃ hh (norm_nonneg _) (by norm_num)).trans (by norm_num)

variable {m : ℕ} {a b : ℝ} {g k W : Field}

theorem Bound.inverse (hg : Bound m g a) (h : Parabolic.Continuation.Data 1 (1/2) 2 g k) :
    Bound m (fun x => (g x)⁻¹) (inverseCost a m) := by
  have hi := Weighted.matrix_inverse isOpen_univ (by simp : (1:ℕ∞ω) ≤ ∞)
    h.metric.contDiffOn (fun x _ => (h.positive x).det_pos.ne')
  have hs := contDiffOn_univ.mp hi.1
  induction m with
  | zero => exact zero hs (by norm_num [inverseCost]) (fun x _ => inverse_le h x)
  | succ m ih =>
    have h₀ := ih hg.lower
    have ha := hg.nonneg
    have hn := h₀.nonneg
    have hb : 4 ≤ inverseCost a (m+1) := by
      rw [inverseCost]
      exact le_add_of_nonneg_right (by positivity)
    refine step hs (by linarith) (fun x _ => (inverse_le h x).trans hb) fun i => ?_
    have he : part i (fun x => (g x)⁻¹) =
        fun x => -(g x)⁻¹ * part i g x * (g x)⁻¹ :=
      funext fun x => hi.2 x (mem_univ _) _
    rw [he,inverseCost]
    exact (bilinear matMul (bilinear matMul h₀.neg (hg.diff i)) h₀).mono le_rfl
      (le_add_of_nonneg_left (by norm_num))

private def opSize {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) := ‖B‖

def projectCost (m : ℕ) (a : ℝ) :=
  1 + 2^m * ‖scale‖ * (2^m * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖(1/3:ℝ)‖ *
    (2^m * opSize pairing * inverseCost a m)) * a

theorem Bound.projected (hg : Bound m g a) (h : Parabolic.Continuation.Data 1 (1/2) 2 g k)
    (hw : Bound m W b) :
    Bound m (fun x => project (g x) (W x)) (projectCost m a * b) := by
  have ht := bilinear pairing (hg.inverse h) hw
  have hu := bilinear (ContinuousLinearMap.mul ℝ ℝ) (const m (1/3:ℝ)) ht
  have hb := hw.sub (bilinear scale hu hg)
  have he : (fun x => project (g x) (W x)) =
      fun x => W x - scale ((ContinuousLinearMap.mul ℝ ℝ) (1/3) (pairing (g x)⁻¹ (W x))) (g x) := by
    funext x
    rw [pairing_apply]
    rfl
  rw [he]
  refine hb.mono le_rfl (le_of_eq ?_)
  unfold projectCost opSize
  ring

end Curvature.Initial.Annulus.Auxiliary
