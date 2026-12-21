import Curvature.Weighted.Elliptic.Euclidean.Low
import Curvature.Measure.Mollifier.Compact
import Curvature.Measure.Mollifier.H1
import Curvature.Sobolev.Morrey.Weak
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Continuous classical derivatives of the Euclidean pieces

For Theorem 16.31 (`st:a3-jacobi:weaker`), apply Morrey to the weak
gradient. The mollifications and their full derivatives converge on
the same compact balls. Passing to the limit identifies the continuous
representative of the gradient with the actual Fréchet derivative.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis Gradient HasWeakGradient)
open Sobolev.Morrey (Bounds)

variable {v z : X → ℝ} {F : X → X} {δ : ℝ}

theorem classical_of_gradient (hz : Continuous z) (hF : Continuous F)
    (hw : HasWeakGradient ⊤ z F) :
    ContDiff ℝ 1 z ∧ ∀ x, fderiv ℝ z x = innerSL ℝ (F x) := by
  obtain ⟨ρ,_⟩ := Sobolev.exists_unit_mollifier (V := X)
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) := ρ.convolve (hr n) z
  let g (n : ℕ) := ρ.convolve (hr n) F
  have he (n) (x) : fderiv ℝ (f n) x = innerSL ℝ (g n x) := by
    refine dual_eq fun i => ?_
    have h := ρ.gradient_convolve (hr n) hw hF.locallyIntegrable
    exact congrArg (fun u => u i) (congrFun h x)
  have hd (n) (x) : HasFDerivAt (f n) (innerSL ℝ (g n x)) x := by
    rw [← he]
    exact ((ρ.contDiff_convolve (hr n) hz.locallyIntegrable).differentiable (by simp) x).hasFDerivAt
  have hl (x) : HasFDerivAt z (innerSL ℝ (F x)) x := by
    have hu := ρ.uniform (Ω := ⊤) hz.continuousOn (subset_univ _)
      (isCompact_closedBall x 1) hr ht
    have hv := ρ.uniform (Ω := ⊤) hF.continuousOn (subset_univ _)
      (isCompact_closedBall x 1) hr ht
    have hf' : TendstoUniformlyOn (fun n y => innerSL ℝ (g n y)) (fun y => innerSL ℝ (F y))
        atTop (Metric.ball x 1) := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv ε hε] with n hn
      intro y hy
      rw [dist_eq_norm,← map_sub,innerSL_apply_norm,← dist_eq_norm]
      exact hn y (ball_subset_closedBall hy)
    exact hasFDerivAt_of_tendstoUniformlyOn (f := f) (g := z) isOpen_ball hf'
      (fun n y _ => hd n y) (fun y hy => hu.tendsto_at (ball_subset_closedBall hy))
      (mem_ball_self zero_lt_one)
  exact ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_,(innerSL ℝ).continuous.comp hF,hl⟩,
    fun x => (hl x).fderiv⟩

theorem gradient_morrey (hd : δ ≤ 0) (hv : MemWeighted ⊤ 2 δ v)
    (hh : MemLp (hessian ⊤ v) 4 volume) :
    ∃ G : X → X, Continuous G ∧ G =ᵐ[volume] gradient ⊤ v ∧
      Bounds univ 4 G (eLpNorm (gradient ⊤ v) 4 volume) (eLpNorm (hessian ⊤ v) 4 volume) := by
  have hm := (hv.1.of_le (by decide : 1 ≤ 2)).gradient_local.aestronglyMeasurable
  rw [vol_top] at hm
  have hg : MemLp (gradient ⊤ v) (ENNReal.ofReal 4) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact ⟨hm,(gradient_bound hd hv 4 (by simp)).trans_lt (ENNReal.mul_lt_top
      (lowCost_finite δ) hv.2)⟩
  obtain ⟨G,hG,he,hb,_⟩ := Sobolev.Morrey.whole (by norm_num : (↑(3:ℕ):ℝ) < 4)
    hg (by rwa [ENNReal.ofReal_ofNat]) hv.1.weak_derivative_gradient
  rw [ENNReal.ofReal_ofNat] at hb
  exact ⟨G,hG,he,hb⟩

theorem classical_rep (hd : δ ≤ 0) (hv : MemWeighted ⊤ 2 δ v)
    (hh : MemLp (hessian ⊤ v) 4 volume) (hz : Continuous z) (he : z =ᵐ[volume] v) :
    ContDiff ℝ 1 z ∧ fderiv ℝ z =ᵐ[volume] Graph.first ⊤ v ∧
      ∀ x, ‖fderiv ℝ z x‖ₑ ≤
        ENNReal.ofReal (Sobolev.Morrey.unitVolume 3 ^ (-1 / 4:ℝ)) *
          eLpNorm (gradient ⊤ v) 4 volume +
        ENNReal.ofReal (Sobolev.Morrey.constant 3 4) * eLpNorm (hessian ⊤ v) 4 volume := by
  obtain ⟨G,hG,hg,hb⟩ := gradient_morrey hd hv hh
  have hw := (hv.1.of_le (by decide : 1 ≤ 2)).weak_gradient
  have hw' : HasWeakGradient ⊤ z G := by
    refine ⟨hw.1.congr (ae_restrict_of_ae he.symm),fun i => (hw.2 i).congr
      (ae_restrict_of_ae he.symm) (ae_restrict_of_ae ?_)⟩
    filter_upwards [hg] with x hx using congrArg (fun u => u i) hx.symm
  obtain ⟨hc,hd'⟩ := classical_of_gradient hz hG hw'
  refine ⟨hc,?_,fun x => ?_⟩
  · filter_upwards [hg] with x hx
    rw [hd',hx,first_eq]
  · rw [hd',← ofReal_norm,innerSL_apply_norm,ofReal_norm]
    exact hb.1 x (mem_univ x)

theorem euclidean_c1 {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {v : X → ℝ}, MemWeighted ⊤ 2 δ v →
      MemLp (hessian ⊤ v) 4 volume → ∃ z, ContDiff ℝ 1 z ∧ z =ᵐ[volume] v ∧
      ∀ x, ‖fderiv ℝ z x‖ₑ ≤ C * (weightedNorm ⊤ 2 δ v + eLpNorm (hessian ⊤ v) 4 volume) := by
  let a := ENNReal.ofReal (Sobolev.Morrey.unitVolume 3 ^ (-1 / 4:ℝ))
  let b := ENNReal.ofReal (Sobolev.Morrey.constant 3 4)
  refine ⟨a * lowCost δ + b,ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lowCost_finite δ),ENNReal.ofReal_lt_top⟩,
    fun {v} hv hh => ?_⟩
  obtain ⟨z,⟨hc,he,_⟩,_⟩ := hv.pointwise
  obtain ⟨hz,_,hb⟩ := classical_rep hd.2.le hv hh hc he
  refine ⟨z,hz,he,fun x => (hb x).trans ?_⟩
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_right ((gradient_bound hd.2.le hv 4 (by simp)).trans
    (mul_le_mul_right le_self_add _)) _) (mul_le_mul_right le_add_self _)

end Curvature.Weighted.Elliptic
