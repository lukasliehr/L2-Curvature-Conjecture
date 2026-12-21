import Curvature.Restart.WeightedData.Continuity.Mass
import Curvature.Restart.WeightedTransport.MetricEvolution

/-!
# Ordered jets of the fields and their differences

Spatial derivatives are taken on the open exterior. They extend
jointly to any time faces at which the two fields have the given
local smooth extensions.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

open RicciCoordinates (part)
open Transport (smooth_part diff)

variable {r s : ℝ} {J : Set ℝ} {u v g k : X → Mat} {x : X}

theorem slice_smooth {f : ℝ → X → Mat} (hf : Joint J r f) (hs : s ∈ J) :
    ContDiffOn ℝ ∞ (f s) (exterior r) := by
  refine (exterior r).isOpen.contDiffOn_iff.mpr fun x hx => ?_
  obtain ⟨G,U,ho,hm,hd,he⟩ := hf s hs x hx
  have hh : ContDiffAt ℝ ∞ (fun y => G (s,y)) x :=
    (hd.contDiffAt (ho.mem_nhds hm)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  refine hh.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun y : X => (s,y)) x := by fun_prop
  filter_upwards [hc.eventually (ho.eventually_mem hm),(exterior r).isOpen.eventually_mem hx]
    with y hy hy' using (he (show (s,y) ∈ _ from ⟨hy,hs,hy'⟩)).symm

theorem D_word_joint {f : ℝ → X → Mat} (hf : Joint J r f) (j : ℕ)
    (σ : Weighted.StringIndex j) : Joint J r (fun t x => D j (f t) x σ) := by
  induction j with
  | zero => simp only [D_zero]; exact hf
  | succ j ih =>
    simp only [D_succ]
    exact (ih (fun i => σ i.succ)).spatial (σ 0)

theorem D_joint {f : ℝ → X → Mat} (hf : Joint J r f) (j : ℕ) :
    ContinuousOn (fun z : ℝ × X => D j (f z.1) z.2) (J ×ˢ (exterior r : Set X)) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun σ =>
    (D_word_joint hf j σ).continuous)

private theorem word_smooth (hu : ContDiffOn ℝ ∞ u (exterior r))
    (j : ℕ) (σ : Weighted.StringIndex j) :
    ContDiffOn ℝ ∞ (fun x => D j u x σ) (exterior r) := by
  induction j with
  | zero => simp only [D_zero]; exact hu
  | succ j ih =>
    simp only [D_succ]
    exact smooth_part (ih (fun i => σ i.succ)) (σ 0)

theorem D_sub (hu : ContDiffOn ℝ ∞ u (exterior r)) (hv : ContDiffOn ℝ ∞ v (exterior r))
    (j : ℕ) : ∀ x ∈ exterior r, D j (u - v) x = D j u x - D j v x := by
  induction j with
  | zero =>
    intro x _
    exact PiLp.ext fun σ => by rw [PiLp.sub_apply,D_zero,D_zero,D_zero,Pi.sub_apply]
  | succ j ih =>
    intro x hx
    apply PiLp.ext
    intro σ
    let τ : Weighted.StringIndex j := fun i => σ i.succ
    have he : (fun y => D j (u - v) y τ) =ᶠ[𝓝 x]
        ((fun y => D j u y τ) - (fun y => D j v y τ)) := by
      filter_upwards [(exterior r).isOpen.eventually_mem hx] with y hy
      rw [ih y hy,PiLp.sub_apply,Pi.sub_apply]
    rw [PiLp.sub_apply,D_succ,D_succ,D_succ]
    exact DFunLike.congr_fun ((he.fderiv_eq (𝕜 := ℝ)).trans
      (fderiv_sub (diff (word_smooth hu j τ) hx) (diff (word_smooth hv j τ) hx)))
      (Sobolev.axis (σ 0))

theorem D_shift (g : X → Mat) (j : ℕ) :
    D (j+1) (fun x => g x - I) = D (j+1) g := by
  induction j with
  | zero =>
    funext x
    apply PiLp.ext
    intro σ
    simp only [D_succ,D_zero]
    exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (x := x) (f := g) I) _
  | succ j ih =>
    funext x
    apply PiLp.ext
    intro σ
    rw [D_succ,D_succ,ih]

theorem square_eq (hg : ContDiffOn ℝ ∞ g (exterior r))
    (hk : ContDiffOn ℝ ∞ k (exterior r)) (hx : x ∈ exterior r) :
    square (fun y => g y - I) k x = Wsq g k x := by
  rw [square,Wsq,Usq,D_shift g 0,D_shift g 1,D_H hg hx,D_K hk hx]
  ring

theorem outer_square_eq (hg : ContDiffOn ℝ ∞ g (exterior r))
    (hk : ContDiffOn ℝ ∞ k (exterior r)) :
    outer r (square (fun y => g y - I) k) = outer r (Wsq g k) :=
  lintegral_congr_ae ((ae_restrict_mem (exterior r).isOpen.measurableSet).mono fun _ hx =>
    congrArg ENNReal.ofReal (square_eq hg hk hx))

private theorem norm_sq_le {V : Type*} [NormedAddCommGroup V] (a b : V) :
    ‖a-b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
    (by nlinarith only [sq_nonneg (‖a‖ - ‖b‖)])

theorem square_sub (hu : ContDiffOn ℝ ∞ u (exterior r)) (hv : ContDiffOn ℝ ∞ v (exterior r))
    (hg : ContDiffOn ℝ ∞ g (exterior r)) (hk : ContDiffOn ℝ ∞ k (exterior r))
    (hx : x ∈ exterior r) :
    square (u-v) (g-k) x ≤ 2 * (square u g x + square v k x) := by
  unfold square
  rw [Pi.sub_apply,Pi.sub_apply,D_sub hu hv 1 x hx,D_sub hu hv 2 x hx,D_sub hg hk 1 x hx]
  linarith only [mul_le_mul_of_nonneg_left (norm_sq_le (u x) (v x))
    (sq_nonneg (weight x)⁻¹),norm_sq_le (D 1 u x) (D 1 v x),
    mul_le_mul_of_nonneg_left (norm_sq_le (D 2 u x) (D 2 v x)) (sq_nonneg (weight x)),
    norm_sq_le (g x) (k x),
    mul_le_mul_of_nonneg_left (norm_sq_le (D 1 g x) (D 1 k x)) (sq_nonneg (weight x))]

theorem square_self (hu : ContDiffOn ℝ ∞ u (exterior r))
    (hk : ContDiffOn ℝ ∞ k (exterior r)) (hx : x ∈ exterior r) :
    square (u-u) (k-k) x = 0 := by
  rw [square,Pi.sub_apply,Pi.sub_apply,D_sub hu hu 1 x hx,D_sub hu hu 2 x hx,
    D_sub hk hk 1 x hx]
  simp

end Curvature.Restart.Exterior.Continuity
