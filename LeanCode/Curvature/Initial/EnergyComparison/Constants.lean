import Curvature.Initial.EnergyComparison.Basic

/-!
# Numerical constants for comparison on the energy space

All three tensor orders admit the common factors 1/3 and 3. Combined
with the connection correction these give the factor four required
in `st:active-inverse:selected:metric`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.EnergyComparison
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open FIO (Scalar)
open FIO.Spectral (Energy)
open FIO.Homogeneous (Dot Hessian Partials)
open Sobolev (L2Class axis Gradient HasWeakGradient HasWeakDeriv S₃)
open MetricCoefficients (One Two Gamma Gamma_mul scalarNorm oneNorm twoNorm)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field}

open MetricCoefficients (lower upper Compared)

theorem lower_third {k : ℕ} (hk : k ≤ 2) : 1/3 ≤ lower k := by
  apply Real.le_sqrt_of_sq_le
  have hp : (1/2:ℝ)^2 ≤ (1/2:ℝ)^k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hs : 4/9 ≤ √((2/3:ℝ)^3) := Real.le_sqrt_of_sq_le (by norm_num)
  exact (show (1/3:ℝ)^2 = (1/2:ℝ)^2 * (4/9) by norm_num).trans_le
    (mul_le_mul hp hs (by norm_num) (by positivity))

theorem upper_three {k : ℕ} (hk : k ≤ 2) : upper k ≤ 3 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  have hp : (3/2:ℝ)^k ≤ (3/2:ℝ)^2 := pow_le_pow_right₀ (by norm_num) hk
  have hs : √((2:ℝ)^3) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact (mul_le_mul hp hs (by positivity) (by norm_num)).trans (by norm_num)

theorem three {k : ℕ} (hk : k ≤ 2) {u v : ℝ≥0∞} (h : Compared k u v) :
    u ≤ 3 * v ∧ v ≤ 3 * u := by
  have hl : 1 ≤ (3:ℝ≥0∞) * ENNReal.ofReal (lower k) := by
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.one_le_ofReal.mpr (by linarith [lower_third hk])
  have hu : ENNReal.ofReal (upper k) ≤ 3 :=
    (ENNReal.ofReal_le_ofReal (upper_three hk)).trans_eq (by norm_num)
  refine ⟨?_,h.2.trans (mul_le_mul_left hu _)⟩
  exact (le_mul_of_one_le_left' hl).trans (by rw [mul_assoc]; exact mul_le_mul_right h.1 _)

def Comparable (u v : ℝ≥0∞) := u ≤ 4 * v ∧ v ≤ 4 * u

theorem four {k : ℕ} (hk : k ≤ 2) {u v : ℝ≥0∞} (h : Compared k u v) : Comparable u v := by
  obtain ⟨h₁,h₂⟩ := three hk h
  exact ⟨h₁.trans (mul_le_mul_left (by norm_num) _),h₂.trans (mul_le_mul_left (by norm_num) _)⟩

theorem Comparable.add {u v x y : ℝ≥0∞} (h : Comparable u v) (k : Comparable x y) :
    Comparable (u+x) (v+y) := by
  rw [Comparable,mul_add,mul_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem Comparable.bounds {u v : ℝ≥0∞} (h : Comparable u v) :
    u / 4 ≤ v ∧ v ≤ 4 * u :=
  ⟨(ENNReal.div_le_iff' (by norm_num) (by norm_num)).mpr h.1,h.2⟩

theorem perturb {u v w : ℝ≥0∞} (hu : u < ⊤) (hv : v < ⊤) (h : Compared 2 v w)
    (hl : u ≤ v + 1/4 * u) (hh : v ≤ u + 1/4 * u) : Comparable u w := by
  have hw := h.finite_iff.mpr hv
  obtain ⟨h₁,h₂⟩ := three le_rfl h
  have ha := ENNReal.toReal_mono (by finiteness) hl
  have hb := ENNReal.toReal_mono (by finiteness) hh
  have hc := ENNReal.toReal_mono (by finiteness) h₁
  have hd := ENNReal.toReal_mono (by finiteness) h₂
  rw [ENNReal.toReal_add hv.ne (by finiteness)] at ha
  rw [ENNReal.toReal_add hu.ne (by finiteness)] at hb
  rw [Comparable,← ENNReal.toReal_le_toReal hu.ne (by finiteness),
    ← ENNReal.toReal_le_toReal hw.ne (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_div] at ha hb hc hd ⊢
  constructor <;> linarith only [ha,hb,hc,hd,ENNReal.toReal_nonneg (a := u)]

variable (hg : Inversion.Metric g) (hη : η g ≤ 1/2)
include hg hη

theorem energy (z : Energy) : Comparable (E z) (Eg g z) := by
  unfold E Eg
  rw [Lp.enorm_def,Lp.enorm_def]
  exact (four (by decide : 1 ≤ 2) (MetricCoefficients.one_comparison hg hη _)).add
    (four (by decide : 0 ≤ 2) (MetricCoefficients.scalar_comparison hg hη _))

theorem velocity (v : Scalar) : Comparable (first v) (metricFirst g v) := by
  by_cases hv : ∃ Y, Weak v Y
  · obtain ⟨Y,hy⟩ := hv
    rw [first_eq hy,metricFirst_eq g hy,Lp.enorm_def]
    exact four (by decide : 1 ≤ 2) (MetricCoefficients.one_comparison hg hη _)
  rw [first,metricFirst,cost_empty _ hv,cost_empty _ hv]
  simp [Comparable]

end Curvature.Initial.EnergyComparison
