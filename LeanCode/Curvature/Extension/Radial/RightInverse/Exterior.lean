import Curvature.Extension.Radial.RightInverse.Matrix
import Curvature.Extension.Radial.RightInverse.Multiplier

/-!
# Exterior support and covariance of the actual integral formula

The strict radial inequality excludes the cone whenever the output
point lies inside the unit ball and the active input lies outside it.
No boundary value of a Sobolev representative is required.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace Curvature.Extension.Radial

open Weighted Classical

section Translation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem translate_member (h : X) (u : Z E) :
    MemLp (fun x => p x • translate h u.repr x) 2 volume := by
  have hm := measurePreserving_add_right volume h
  have hu := (zMem u).comp_measurePreserving hm
  refine hu.of_le_mul (c := p h) (p_continuous.aestronglyMeasurable.smul
    ((zRepr_measurable u).comp_quasiMeasurePreserving hm.quasiMeasurePreserving)) ?_
  filter_upwards with x
  simp only [Function.comp_apply, translate, norm_smul, Real.norm_of_nonneg (p_pos _).le]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he := norm_sub_le (x + h) h
  rw [add_sub_cancel_right] at he
  unfold p
  nlinarith [mul_nonneg (norm_nonneg h) (norm_nonneg (x + h))]

def translateZ (h : X) (u : Z E) : Z E :=
  source (f := translate h u.repr) (translate_member h u)

theorem translateZ_repr (h : X) (u : Z E) :
    (translateZ h u).repr =ᵐ[volume] translate h u.repr :=
  source_repr _

def translateY (h : X) (u : Y) : Y :=
  WithLp.toLp 2 (translateZ h u.fst, translateZ h u.snd)

theorem translateY_fst (h : X) (u : Y) :
    (translateY h u).fst.repr =ᵐ[volume] translate h u.fst.repr := translateZ_repr _ _

theorem translateY_snd (h : X) (u : Y) :
    (translateY h u).snd.repr =ᵐ[volume] translate h u.snd.repr := translateZ_repr _ _

end Translation

def innerBall := Metric.ball (0 : X) 1

def Outside {E : Type*} [Zero E] (f : X → E) := f =ᵐ[volume.restrict innerBall] 0

def ExteriorSource (u : Y) := Outside u.fst.repr ∧ Outside u.snd.repr

def ExteriorCorrection (z : Correction) :=
  Outside z.val.fst.repr ∧ Outside z.val.snd.repr

theorem excludes_cone {χ : Transition} {d : Dir} {x y : X}
    (hx : x ∈ innerBall) (hy : y ∉ innerBall) (ht : theta χ d y ≠ 0) : x - y ∉ cone d := by
  intro hc
  have h := cone_increases_radius ht hc
  rw [add_sub_cancel] at h
  apply hy
  rw [innerBall, Metric.mem_ball, dist_zero_right]
  exact h.trans (by simpa [innerBall, Metric.mem_ball] using hx)

section Raw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Entrywise evaluation of the finite sum of convolutions. -/
def kernelSum (K : Dir → X → E →ₗ[ℝ] Matrix3) (b : Dir → X →ᵇ ℝ) (f : X → E)
    (x : X) : Matrix3 :=
  Matrix.of fun i j => ∑ a, ∫ y, K a (x - y) (b a y • f y) i j

def raw (K : Dir → X → E →ₗ[ℝ] Matrix3) (χ : Transition) (h : X) (f : X → E) :=
  kernelSum K (fun a => shifted χ a h) f

theorem kernelSum_congr (K : Dir → X → E →ₗ[ℝ] Matrix3) (b : Dir → X →ᵇ ℝ)
    {f g : X → E} (he : f =ᵐ[volume] g) : kernelSum K b f = kernelSum K b g := by
  funext x
  apply Matrix.ext
  intro i j
  simp only [kernelSum, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

theorem raw_translate (K : Dir → X → E →ₗ[ℝ] Matrix3) (χ : Transition) (h : X)
    (f : X → E) :
    translate h (raw K χ 0 f) = raw K χ h (translate h f) := by
  funext x
  apply Matrix.ext
  intro i j
  simp only [translate, raw, kernelSum, Matrix.of_apply, shifted_apply, add_zero]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_add_right_eq_self _ h]
  simp only [add_sub_add_right_eq_sub]

theorem raw_exterior (K : Dir → X → E →ₗ[ℝ] Matrix3)
    (hk : ∀ a z, z ∉ cone a → ∀ u, K a z u = 0)
    (χ : Transition) {f : X → E} (hf : Outside f) {x : X} (hx : x ∈ innerBall) :
    raw K χ 0 f x = 0 := by
  apply Matrix.ext
  intro i j
  simp only [raw, kernelSum, Matrix.of_apply, shifted_apply, add_zero, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply integral_eq_zero_of_ae
  filter_upwards [(ae_restrict_iff' (s := innerBall) measurableSet_ball).mp hf] with y hy
  by_cases hb : y ∈ innerBall
  · simp [show f y = 0 from hy hb]
  by_cases ht : theta χ a y = 0
  · simp [ht]
  rw [hk _ _ (excludes_cone hx hb ht)]
  rfl

end Raw

theorem K₂_off (a : Dir) (z : X) (hz : z ∉ cone a) (u : ℝ) : K₂ a z u = 0 := by
  apply Matrix.ext
  intro i j
  have h := (K₂_entries a i j).2.2.2 z hz
  rw [K₂_apply, one_smul] at h
  rw [K₂_apply, Matrix.smul_apply, h, smul_zero, Matrix.zero_apply]

theorem K₁_off (a : Dir) (z : X) (hz : z ∉ cone a) (u : X) : K₁ a z u = 0 := by
  apply Matrix.ext
  intro i j
  rw [K₁_apply, Matrix.sum_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [Matrix.smul_apply, (K₁_entries a k i j).2.2.2 z hz, smul_zero]

end Curvature.Extension.Radial
