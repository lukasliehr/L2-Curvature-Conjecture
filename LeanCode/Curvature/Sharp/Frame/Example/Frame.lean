import Curvature.Sharp.Frame.Basic
import Curvature.Sharp.Frame.Example.Cube

/-!
# An orthonormal frame of exact regularity C²

The frame rotates through a small angle specified by its sine.
It is constant off the disk and cannot be three times continuously
differentiable at the origin.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Real Topology ContDiff InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Frame.Example
open Heat.Plane (Comparable)
open Sobolev (axis norm_axis)
variable (C : Cutoff)

def θ (x : X) := C.χF x * h (x 0) / 16
def b (x : X) := √(1 - θ C x ^ 2)
def vector (x : X) (i : Fin 2) : X :=
  if i = 0 then WithLp.toLp 2 ![b C x,θ C x] else WithLp.toLp 2 ![-θ C x,b C x]

theorem θ_small (x : X) : |θ C x| ≤ 1/2 := by
  by_cases hx : 2 ≤ ‖x‖
  · simp [θ,C.zero x hx]
  have hu : |x 0| ≤ 2 := (PiLp.norm_apply_le x 0).trans (not_le.mp hx).le
  have hc : |C.χF x| ≤ 1 := by
    rw [C.radial_eq x]
    exact abs_le.mpr ⟨by linarith [(C.range (norm_nonneg x)).1],(C.range (norm_nonneg x)).2⟩
  rw [θ,h,abs_div,abs_mul,abs_pow,abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 16)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) hu 3) (by positivity) zero_le_one)
    (by norm_num : (0:ℝ) ≤ 16)).trans (by norm_num)

theorem θ_regular : ContDiff ℝ 2 (θ C) :=
  ((C.smooth.of_le (show (2:ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).mul
    (regular.comp (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff)).div_const _

theorem radicand (x : X) : 3/4 ≤ 1 - θ C x ^ 2 := by
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (θ_small C x) 2
  rw [sq_abs] at h₀
  linarith

theorem b_regular : ContDiff ℝ 2 (b C) :=
  ContDiff.sqrt (contDiff_const.sub ((θ_regular C).pow 2)) fun x =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (radicand C x))

theorem vector_regular (i : Fin 2) : ContDiff ℝ 2 (fun x => vector C x i) := by
  refine (contDiff_piLp 2).mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [vector] <;>
    first | exact θ_regular C | exact b_regular C | exact (θ_regular C).neg

theorem ortho (x : X) : Orthonormal ℝ (vector C x) := by
  have hb : b C x ^ 2 = 1 - θ C x ^ 2 :=
    Real.sq_sqrt (le_trans (by norm_num) (radicand C x))
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    rw [PiLp.inner_apply,Fin.sum_univ_two] <;>
    simp [vector] <;> ring_nf <;> nlinarith

def e (x : X) : Basis₂ :=
  basisOfLinearIndependentOfCardEqFinrank (ortho C x).linearIndependent finrank_euclideanSpace.symm

theorem e_apply (x : X) (i : Fin 2) : e C x i = vector C x i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) i

theorem e_regular (i : Fin 2) : ContDiff ℝ 2 (fun x => e C x i) := by
  simp_rw [e_apply]
  exact vector_regular C i

theorem θ_obstruction : ¬ContDiffAt ℝ 3 (θ C) 0 := by
  intro hc
  let j : ℝ →L[ℝ] X := ContinuousLinearMap.toSpanSingleton ℝ (axis 0)
  have he : ContDiffAt ℝ 3 (fun t => θ C (j t) * 16) 0 := by
    have hh : ContDiffAt ℝ 3 (θ C) (j 0) := by rwa [map_zero]
    exact (hh.comp 0 j.contDiff.contDiffAt).mul contDiffAt_const
  apply obstruction
  apply he.congr_of_eventuallyEq
  have hsmall : ∀ᶠ y : X in 𝓝 (j 0), ‖y‖ < 1 := by
    rw [map_zero]
    exact continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [j.continuous.continuousAt.eventually hsmall] with t ht
  have hj : (j t) 0 = t := by simp [j,axis]
  rw [θ,C.one _ ht.le,hj,one_mul,div_mul_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]

theorem not_three : ¬ContDiffAt ℝ 3 (fun x => e C x 0) 0 := by
  intro hh
  apply θ_obstruction C
  have he := (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff.contDiffAt.comp (0:X) hh
  simpa [Function.comp_def,e_apply,vector] using he

end Curvature.Sharp.Frame.Example
