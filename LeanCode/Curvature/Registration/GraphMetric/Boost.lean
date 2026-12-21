import Curvature.Registration.GraphMetric.Algebra
import Curvature.Registration.GraphMetric.Reference

/-!
# An observer in the normal chart

The pointwise inequalities of st:fd034-2:graph-metric only need the
normal chart hypothesis on the comparison box. Neither the coordinate
time axis nor the lapse is extended away from that set.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A" => 𝓘(ℝ,Model)

namespace CapReference
open GraphMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ) {q : M} {z : Target}


include R in
theorem flat_normal (q : M) (v : TangentSpace I q) :
    g q (normal I g τ q) v = -lapse I g τ q * mvfderiv I τ q v := by
  rw [normal,map_smul,smul_apply,smul_eq_mul,R.metric.gradient_pairing]

structure Boost (R : CapReference p I g J τ) (q : M) (W : TangentSpace I q) (ν : ℝ) : Prop where
  source : q ∈ R.y.source
  inside : R.y.toFun q ∈ p.Q
  unit : g q W W = -1
  pairing : g q W (normal I g τ q) = -ν
  positive : 0 < ν
  upper : ν ≤ 5/4

namespace Boost
variable {R} {W : TangentSpace I q} {ν : ℝ} (B : R.Boost q W ν)

include B

theorem lower : 1 ≤ ν := by
  have H := (R.metric.observer_form_comparison B.unit (normal_unit (R.timelike q))
    (B.pairing.trans_lt (neg_neg_of_pos B.positive))).1
  rwa [B.pairing,neg_neg] at H

theorem cauchy (v : TangentSpace I q) :
    (g q W v - ν * g q (normal I g τ q) v)^2 ≤
      (ν^2-1) * (g q v v + (g q (normal I g τ q) v)^2) := by
  obtain ⟨_,hb⟩ := R.metric.frame q
  exact projected_cauchy hb (R.metric.symm _) (normal_unit (R.timelike q)) B.unit B.pairing v

theorem projection (v : TangentSpace I q) :
    let T := normal I g τ q
    let l := ‖mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q v‖
    p.M⁻¹ * l^2 ≤ g q v v + (g q T v)^2 ∧
    g q v v + (g q T v)^2 ≤ p.M * l^2 := by
  intro T l
  let d := g q T v
  let w := v + d • T
  have ht : g q T T = -1 := normal_unit (R.timelike q)
  have he : g q T w = 0 := by
    rw [show w = v + d • T from rfl,map_add,map_smul,ht,smul_eq_mul,mul_neg_one]
    exact add_neg_cancel _
  have hw : mvfderiv I τ q w = 0 := by
    rw [show g q T w = _ from R.flat_normal q w] at he
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (lapse_pos (R.timelike q)).ne')
  have hn : g q w w = g q v v + (g q T v)^2 := by
    calc
      _ = g q v w + d * g q T w := by
        exact (DFunLike.congr_fun (map_add (g q) v (d • T)) w).trans (by
          rw [add_apply,map_smul (g q),smul_apply,smul_eq_mul])
      _ = _ := by
        rw [he,mul_zero,add_zero,show w = v + d • T from rfl,map_add,map_smul,
          smul_eq_mul,R.metric.symm q v T,sq]
  have H := R.spatial_norm B.source B.inside w hw
  rw [hn] at H
  have hx : mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q w =
      mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q v := by
    rw [show w = v + d • T from rfl,map_add,map_smul,
      show mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q T = 0 from
        R.space_normal B.source B.inside,smul_zero,add_zero]
  rwa [hx] at H

theorem vertical (v : TangentSpace I q) {d n : ℝ} (hn : 0 < n) (hn' : n ≤ 1)
    (ht : g q W v = -n) (hy : mvfderiv I R.y.toFun q v = d • axis 0) :
    d = n / (ν * lapse I g τ q) ∧ d ∈ Ioc 0 3 ∧ g q v v < 0 := by
  let m := lapse I g τ q
  have hm : 0 < m := lapse_pos (R.timelike q)
  have hv : v = d • (m • normal I g τ q) := by
    apply (R.coords_invertible B.source).injective
    rw [hy,map_smul,map_smul,R.coord_normal B.source B.inside]
    exact congrArg (d • ·) (smul_inv_smul₀ hm.ne' _).symm
  have hν := B.lower
  have hν' := B.positive
  have hd : d = n / (ν * m) := by
    rw [hv,map_smul,map_smul,smul_eq_mul,smul_eq_mul,B.pairing] at ht
    apply (eq_div_iff (mul_pos hν' hm).ne').mpr
    linarith only [ht]
  have hp := hd.symm ▸ div_pos hn (mul_pos hν' hm)
  refine ⟨hd,⟨hp,?_⟩,?_⟩
  · rw [hd, div_le_iff₀ (mul_pos hν' hm)]
    have hh : 1/2 ≤ m := (R.lapse_bounds q).1
    nlinarith only [hn',hh,hν,hm]
  · rw [hv,smul_smul,map_smul (g q),smul_apply,map_smul,normal_unit (R.timelike q),
      smul_eq_mul,smul_eq_mul,mul_neg_one,mul_neg]
    exact neg_neg_of_pos (mul_self_pos.mpr (mul_pos hp hm).ne')

theorem spatial (v : TangentSpace I q) {d : ℝ} {x : X}
    (ht : g q W v = 0) (hy : mvfderiv I R.y.toFun q v = Einstein.point d x) :
    |d| ≤ 5 * Real.sqrt p.M * Real.sqrt (ν-1) * ‖x‖ ∧
    p.G⁻¹ * ‖x‖^2 ≤ g q v v ∧ g q v v ≤ p.M * ‖x‖^2 := by
  have hd : mvfderiv I τ q v = d := by rw [← R.coord_time B.source,hy,Einstein.point_time]
  have hc := B.cauchy v
  have H := B.projection v
  dsimp only at H
  rw [R.coord_space B.source,hy,Einstein.spacePart_point,R.flat_normal,hd,neg_mul,neg_sq] at H
  rw [ht,R.flat_normal,hd,neg_mul,mul_neg,zero_sub,neg_neg,neg_sq] at hc
  have h := slope_metric B.lower B.upper p.one_le (R.lapse_bounds q).1 (norm_nonneg x) H.1 H.2 hc
  rw [add_sub_cancel_right] at h
  exact h

theorem causal (v : TangentSpace I q) (hc : g q v v ≤ 0) (hd : g q W v < 0) :
    ‖mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q v‖ ≤ 5 * p.C₀ * (-g q W v) := by
  let T := normal I g τ q
  have ha := B.cauchy v
  have hh : (ν * (-g q T v) - (-g q W v))^2 ≤ (ν^2-1) * (-g q T v)^2 := by
    rw [mul_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg,neg_sq]
    exact ha.trans (mul_le_mul_of_nonneg_left (add_le_of_nonpos_left hc)
      (by nlinarith [B.lower]))
  obtain ⟨hpos,hb⟩ := causal_time B.lower B.upper (neg_pos.mpr hd) hh
  have hv : v ≠ 0 := by intro he; rw [he,map_zero] at hd; exact lt_irrefl _ hd
  have H := R.speed _ B.source B.inside v ⟨hv,hc,neg_pos.mp hpos⟩
  have hτ : 0 < mvfderiv I τ q v := by
    have H' := neg_pos.mp hpos
    rw [show g q T v = _ from R.flat_normal q v] at H'
    rw [neg_mul,neg_lt_zero] at H'
    exact pos_of_mul_pos_right H' (lapse_pos (R.timelike _)).le
  have ht : mvfderiv I τ q v ≤ 4 * (-g q W v) := by
    rw [show g q T v = _ from R.flat_normal q v] at hb
    nlinarith only [hb,hτ,(R.lapse_bounds q).1]
  exact H.trans ((mul_le_mul_of_nonneg_left ht p.speed_pos.le).trans (by
    linarith only [mul_pos p.speed_pos (neg_pos.mpr hd)]))

theorem velocity {n : ℝ} (hn : 0 < n) :
    ‖mvfderiv I (Einstein.spacePart ∘ R.y.toFun) q (n • W)‖ ≤
      n * Real.sqrt p.M * Real.sqrt (ν^2 - 1) := by
  have H := (B.projection W).1
  rw [B.unit,R.metric.symm q (normal I g τ q),B.pairing,neg_sq,add_comm,← sub_eq_add_neg] at H
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hn]
  exact normal_speed p.one_le hn B.lower H

end Boost
end CapReference
end Curvature.Registration
