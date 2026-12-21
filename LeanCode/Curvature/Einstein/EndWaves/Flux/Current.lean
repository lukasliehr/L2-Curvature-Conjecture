import Curvature.Einstein.EndWaves.Flux.Slices
import Curvature.Wave.System.Speed

/-!
# Quadratic currents for spatial jets

Part 1, `st:fe001-1:waves`, Step 4. We apply the graph lemma to each
multi-index separately and sum only after integration. The coefficient
bounds and the slope threshold are simultaneous for all indices.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.EndWaves.Flux

open Iteration (Domain jets)
open Reduction (State E Op)
open Weighted (JetIndex)
open Iteration.Commutator (forcing)

def coefficient (G : Iteration.Field E) (i : Fin 4) : Point → Op :=
  block i ∘ Function.uncurry G

def component (G : Iteration.Field E) (Y : Point → State) (i : Fin 4) (z : Point) : ℝ :=
  ⟪Y z, coefficient G i z (Y z)⟫

def momentum (G : Iteration.Field E) (Y : Point → State) (z : Point) : Domain :=
  WithLp.toLp 2 fun j : Fin 3 => component G Y j.succ z

def operator (i : Fin 4) : ℝ :=
  max 1 (sSup ((fun z => ‖block i z‖) '' Reduction.region filled))

def slopeBound : ℝ := ∑ j : Fin 3, operator j.succ

def derivBound (i : Fin 4) : ℝ :=
  Iteration.Energy.differentialBound filled (block i)

def change (M : ℝ) : ℝ :=
  ∑ i, derivBound i * (Weighted.euclideanConstant.toReal * M)

theorem one_le_operator (i) : 1 ≤ operator i := le_max_left _ _

theorem slope_pos : 0 < slopeBound := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun j : Fin 3 => fun _ => one_le_operator j.succ
  exact lt_of_lt_of_le (by norm_num) H

theorem change_nonneg {M : ℝ} (hM : 1 ≤ M) : 0 ≤ change M := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _)
    (mul_nonneg ENNReal.toReal_nonneg (zero_le_one.trans hM))

theorem operator_le (i : Fin 4) {z : E} (hz : z ∈ Reduction.region filled) :
    ‖block i z‖ ≤ operator i := by
  have hc := ((block_smooth i).continuousOn.mono (Reduction.region_subset filled)).norm
  exact (le_csSup ((Reduction.region_compact filled).image_of_continuousOn hc).bddAbove
    (mem_image_of_mem _ hz)).trans (le_max_right _ _)

private theorem component_derivative {Y : Point → State} {B : Point → Op} {z : Point}
    (hy : DifferentiableAt ℝ Y z) (hb : DifferentiableAt ℝ B z) (hs : IsSelfAdjoint (B z))
    (v : Point) :
    fderiv ℝ (fun w => ⟪Y w, B w (Y w)⟫) z v =
      2 * ⟪Y z, B z (fderiv ℝ Y z v)⟫ + ⟪Y z, fderiv ℝ B z v (Y z)⟫ := by
  have he : ⟪fderiv ℝ Y z v, B z (Y z)⟫ = ⟪Y z, B z (fderiv ℝ Y z v)⟫ := by
    rw [real_inner_comm]
    exact hs.isSymmetric _ _
  rw [fderiv_inner_apply ℝ hy (hb.clm_apply hy), fderiv_clm_apply hb hy,
    _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    inner_add_right, he]
  ring

variable {a t M : ℝ} {p : ℕ} {G : Iteration.Field E} {U : Iteration.Field State}
    {Y : Point → State} {z : Point}

namespace Data
variable (h : Data a M p G U)
include h

theorem coefficient_smooth (i : Fin 4) :
    ContDiffOn ℝ ∞ (coefficient G i) (strip a) :=
  (block_smooth i).comp h.smooth (fun z hz => Reduction.region_subset filled (h.values z hz))

theorem component_smooth (hy : ContDiffOn ℝ ∞ Y (strip a)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (component G Y i) (strip a) :=
  hy.inner ℝ ((h.coefficient_smooth i).clm_apply hy)

theorem current (hy : ContDiffOn ℝ ∞ Y (strip a)) :
    GraphFlux.Current (-a) a (strip a) (component G Y 0) (momentum G Y) :=
  ⟨by linarith [h.positive],strip_open a,fun z hz => h.mem hz.1 _,
    (h.component_smooth hy 0).of_le (by simp),
    (contDiffOn_piLp 2).mpr fun j => (h.component_smooth hy j.succ).of_le (by simp)⟩

theorem component_bound (hz : z ∈ strip a) (Y : Point → State) (i : Fin 4) :
    |component G Y i z| ≤ operator i * ‖Y z‖^2 :=
  (Wave.quadratic_bound _ _).trans (mul_le_mul_of_nonneg_right
    (operator_le i (h.values z hz)) (sq_nonneg _))

theorem momentum_bound (hz : z ∈ strip a) (Y : Point → State) :
    ‖momentum G Y z‖ ≤ slopeBound * ‖Y z‖^2 := by
  conv_lhs => rw [← Sobolev.sum_coord_axis (momentum G Y z)]
  rw [slopeBound, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,Sobolev.norm_axis,mul_one,Real.norm_eq_abs]
  exact h.component_bound hz Y j.succ

theorem coefficient_bound (hz : z ∈ strip a) (i : Fin 4) :
    ‖fderiv ℝ (coefficient G i) z (dir i)‖ ≤
      derivBound i * (Weighted.euclideanConstant.toReal * M) := by
  have hz' := h.values z hz
  have hd := ((block_smooth i).contDiffAt (Reduction.domain_open.mem_nhds
    (Reduction.region_subset filled hz'))).differentiableAt (by simp)
  have hg := (h.smooth.contDiffAt ((strip_open a).mem_nhds hz)).differentiableAt (by simp)
  have ht := Ioo_subset_Icc_self hz.1
  have hb : ‖U z.1 z.2‖ ≤ Weighted.euclideanConstant.toReal * M := by
    simpa only [Mixed.derivs_zero] using factor_sup (h.curve.smooth ht)
      (h.curve.memSobolev p ht) (h.bound _ ht) (α := 0) (by simpa using h.order) z.2
  rw [coefficient, fderiv_comp (f := Function.uncurry G) z hd hg, ContinuousLinearMap.comp_apply, h.gradient z hz i]
  exact (fderiv ℝ (block i) _).le_of_opNorm_le_of_le
    (Iteration.Energy.differential_le filled (block_smooth i) hz') ((Reduction.row_le i _).trans hb)

theorem divergence (α : Weighted.Index) (ht : t ∈ Ioo (-(2*a)) (2*a)) (x : Domain) :
    let Y := Function.uncurry (jets α U)
    GraphFlux.divergence (component G Y 0) (momentum G Y) (t,x) =
      2 * ⟪Y (t,x), forcing α (h.slice ht) x⟫ +
      ∑ i, ⟪Y (t,x), fderiv ℝ (coefficient G i) (t,x) (dir i) (Y (t,x))⟫ := by
  intro Y
  have hx : (t,x) ∈ strip a := ⟨ht,trivial⟩
  have hy : ContDiffOn ℝ ∞ Y (strip a) := h.jet_smooth α
  have hd := (hy.contDiffAt ((strip_open a).mem_nhds hx)).differentiableAt (by simp)
  have he : GraphFlux.divergence (component G Y 0) (momentum G Y) (t,x) =
      ∑ i, fderiv ℝ (component G Y i) (t,x) (dir i) := by
    rw [Fin.sum_univ_succ, GraphFlux.divergence]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [dir_succ]
    exact ((h.current hy).component_deriv j hx).symm
  rw [he, ← h.commuted ht α x, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    component_derivative hd (((h.coefficient_smooth i).contDiffAt
      ((strip_open a).mem_nhds hx)).differentiableAt (by simp)) (block_symm i (G t x)) _

theorem divergence_bound (α : Weighted.Index) (ht : t ∈ Ioo (-(2*a)) (2*a)) (x : Domain) :
    let Y := Function.uncurry (jets α U)
    ‖GraphFlux.divergence (component G Y 0) (momentum G Y) (t,x)‖ ≤
      (1 + change M) * ‖Y (t,x)‖^2 + ‖forcing α (h.slice ht) x‖^2 := by
  intro Y
  rw [Real.norm_eq_abs, h.divergence α ht x]
  have hx : (t,x) ∈ strip a := ⟨ht,trivial⟩
  have H (v w : State) : |2 * ⟪v,w⟫| ≤ ‖v‖^2 + ‖w‖^2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_real_inner_le_norm v w, sq_nonneg (‖v‖-‖w‖)]
  have he : (∑ i, |⟪Y (t,x), fderiv ℝ (coefficient G i) (t,x) (dir i) (Y (t,x))⟫|) ≤
      change M * ‖Y (t,x)‖^2 := by
    rw [change, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (Wave.quadratic_bound _ _).trans
      (mul_le_mul_of_nonneg_right (h.coefficient_bound hx i) (sq_nonneg _))
  refine (abs_add_le _ _).trans ((add_le_add (H _ _) ((Finset.abs_sum_le_sum_abs _ _).trans he)).trans_eq ?_)
  ring

end Data
end Curvature.Einstein.EndWaves.Flux
