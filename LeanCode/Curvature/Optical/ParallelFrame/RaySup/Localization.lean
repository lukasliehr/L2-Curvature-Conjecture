import Curvature.Optical.ParallelFrame.RaySup.Absorption

/-!
# Compact scalar approximations to the bundle length

For `st:fm096-1:ray-sup` the zero-subtracted regularization stays
below the original length. Dilation supplies the vanishing spatial
cutoff error. Neither approximation increases the time control.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)
open DivCurl.Recovery
open Kato (regularize)

variable {s A δ : ℝ} {f a g : Field}

structure Control (s A : ℝ) (f g a : Field) : Prop extends TimeControl s f g where
  compare : 1 ≤ A
  space : ContinuousOn a (strip s)
  nonneg : ∀ z ∈ strip s, 0 ≤ a z
  spatial : ∀ t ∈ Icc 0 s, ∀ x : X,
    ‖fderiv ℝ (fun y => f (t,y)^2) x‖ ≤ 2 * f (t,x) * (√A * a (t,x))

structure Cutoff where
  χ : X → ℝ
  smooth : ContDiff ℝ ∞ χ
  range : ∀ x, χ x ∈ Icc 0 1
  one : χ 0 = 1
  zero : ∀ x, 2 ≤ ‖x‖ → χ x = 0
  bounded : BddAbove (Set.range fun x => ‖fderiv ℝ χ x‖)

theorem cutoff_exists : Nonempty Cutoff := by
  obtain ⟨χ,h,_,_,hp,_,_,hb,_⟩ := dilated_cutoff 2
  exact ⟨χ,h,fun x => (hp x).1,(hp 0).2.1 (by simp),fun x => (hp x).2.2,hb⟩

namespace Cutoff
variable (c : Cutoff)

def B := ⨆ x, ‖fderiv ℝ c.χ x‖

theorem B_nonneg : 0 ≤ c.B := (norm_nonneg _).trans (le_ciSup c.bounded 0)

def cut (δ : ℝ) (x : X) := c.χ (δ • x)
def test (f : Field) (δ : ℝ) (z : ℝ × X) := c.cut δ z.2 * regularize f δ z

theorem cut_smooth (δ : ℝ) : ContDiff ℝ 1 (c.cut δ) :=
  (c.smooth.of_le (by simp)).comp (f := fun x : X => δ • x) (by fun_prop)

theorem cut_deriv (hδ : 0 < δ) (x : X) : ‖fderiv ℝ (c.cut δ) x‖ ≤ δ * c.B := by
  unfold cut
  simpa only [inv_inv,B] using
    fderiv_dilate_le (c.smooth.differentiable (by simp)) c.bounded (inv_pos.mpr hδ) x

theorem off (f : Field) (hδ : 0 < δ) (t : ℝ) {x : X}
    (hx : x ∉ closedBall (0:X) (2/δ)) : c.test f δ (t,x) = 0 := by
  have hh : 2/δ < ‖x‖ := by simpa [mem_closedBall,not_le] using hx
  have he : c.cut δ x = 0 := c.zero _ (by
    rw [norm_smul,Real.norm_of_nonneg hδ.le,mul_comm]
    exact (div_lt_iff₀ hδ).mp hh |>.le)
  exact mul_eq_zero_of_left he _

theorem limit {z : ℝ × X} (hf : 0 ≤ f z) :
    Tendsto (fun n : ℕ => c.test f (1/(n+1:ℝ)) z) atTop (𝓝 (f z)) := by
  have hc := (c.smooth.continuous.tendsto ((0:ℝ) • z.2)).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const z.2)
  rw [zero_smul,c.one] at hc
  simpa only [one_mul] using! hc.mul (Kato.limit hf)

end Cutoff

def error (A : ℝ) (a f : Field) (c : Cutoff) (δ : ℝ) (z : ℝ × X) :=
  √A * a z + (δ*c.B) * f z

namespace Control
variable (d : Control s A f g a)
include d

theorem smooth_test (c : Cutoff) (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (c.test f δ) (strip s) :=
  ((c.cut_smooth δ).comp_contDiffOn contDiffOn_snd).mul (d.regular hδ)

theorem test_range (c : Cutoff) (hδ : 0 < δ) {z : ℝ × X} (hz : z ∈ strip s) :
    c.test f δ z ∈ Icc 0 (f z) := by
  have h := Kato.range hδ (d.length z hz)
  exact ⟨mul_nonneg (c.range _).1 h.1,(mul_le_of_le_one_left h.1 (c.range _).2).trans h.2⟩

theorem time_test (c : Cutoff) (hδ : 0 < δ) (z : ℝ × X) (hz : z ∈ strip s) :
    |dt s (c.test f δ) z| ≤ g z := by
  have h : dt s (c.test f δ) z = c.cut δ z.2 * dt s (regularize f δ) z :=
    ((has_dt (d.regular hδ) hz.1 z.2).const_mul (c.cut δ z.2)).derivWithin (uniqueDiffOn_Icc d.duration _ hz.1)
  rw [h,abs_mul,abs_of_nonneg (show 0 ≤ c.cut δ z.2 from (c.range _).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (c.range _).2).trans (d.rate hδ z hz)

theorem regular_spatial (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) :
    ‖fderiv ℝ (fun y => regularize f δ (t,y)) x‖ ≤ √A * a (t,x) := by
  let R := √(f (t,x)^2 + δ^2)
  have hp : 0 < R := by unfold R; positivity
  have ha := d.nonneg (t,x) ⟨ht,mem_univ _⟩
  have hd := ((((slice_smooth d.smooth ht).differentiable one_ne_zero x).hasFDerivAt.add_const
    (δ^2)).sqrt (by positivity)).sub_const δ
  have he : fderiv ℝ (fun y => regularize f δ (t,y)) x =
      (1 / (2 * R)) • fderiv ℝ (fun y => f (t,y)^2) x := hd.fderiv
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),one_div,inv_mul_le_iff₀ (by positivity)]
  exact (d.spatial t ht x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (le_add_of_nonneg_right (sq_nonneg _))) (by norm_num)) (by positivity))

theorem space_test (c : Cutoff) (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Icc 0 s) (x : X) :
    ‖fderiv ℝ (fun y => c.test f δ (t,y)) x‖ ≤ error A a f c δ (t,x) := by
  have h := Kato.range hδ (d.length (t,x) ⟨ht,mem_univ _⟩)
  have hd := ((c.cut_smooth δ).differentiable one_ne_zero x).hasFDerivAt.mul
    ((slice_smooth (d.regular hδ) ht).differentiable one_ne_zero x).hasFDerivAt
  refine le_trans (le_of_eq (congrArg norm hd.fderiv)) ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ c.cut δ x from (c.range _).1),
    Real.norm_of_nonneg h.1]
  exact add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) (c.range _).2).trans (d.regular_spatial hδ ht x))
    ((mul_comm _ _).trans_le (mul_le_mul (c.cut_deriv hδ x) h.2 h.1 (mul_nonneg hδ.le c.B_nonneg)))

end Control
end Curvature.Optical.RaySup
