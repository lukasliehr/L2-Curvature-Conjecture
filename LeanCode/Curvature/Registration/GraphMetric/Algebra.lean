import Curvature.Geometry.ObserverComparison.Vectors
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pointwise comparison for a normal reference chart

For st:fd034-2:graph-metric, project the comparison normal and the
test vector to the rest space of the reference normal, then use
Cauchy–Schwarz. The scalar estimates include a vanishing tilt and
a vanishing spatial input.
-/

open Module
noncomputable section

namespace Curvature.Registration.GraphMetric

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : LinearMap.BilinForm ℝ V}
    {b : Basis ι ℝ V} {t : ι} {S T : V} {ν : ℝ}

theorem projected_cauchy (hb : Observer.LorentzFrame g b t)
    (hs : ∀ x y, g x y = g y x) (ht : g T T = -1)
    (hu : g S S = -1) (he : g S T = -ν) (v : V) :
    (g S v - ν * g T v)^2 ≤ (ν^2-1) * (g v v + (g T v)^2) := by
  obtain ⟨c,hc,hC⟩ := hb.adapt hs ht
  have H := hC.ortho.cauchy (S - ν • T) (v + g T v • T)
  rw [hc] at H
  have hv : g v T = g T v := hs _ _
  have h₁ : g (S - ν • T) T = 0 := by
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,ht,he,smul_eq_mul]
    ring
  have h₂ : g (v + g T v • T) T = 0 := by
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,ht,hv,smul_eq_mul]
    ring
  simp only [Observer.form_apply,h₁,h₂,mul_zero,add_zero] at H
  have hU : g (S - ν • T) (S - ν • T) = ν^2-1 := by
    rw [map_sub (g _),map_smul (g _),h₁,smul_zero,sub_zero]
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hu,
      hs T S,he]
    ring
  have hV : g (v + g T v • T) (v + g T v • T) = g v v + (g T v)^2 := by
    rw [map_add (g _),map_smul (g _),h₂,smul_zero,add_zero]
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,sq]
  rw [hU,hV,map_add (g _),map_smul (g _),h₁,smul_zero,add_zero,map_sub,LinearMap.sub_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul] at H
  exact H

theorem causal_time {a c : ℝ} (hν : 1 ≤ ν) (hu : ν ≤ 5/4) (hc : 0 < c)
    (hd : (ν*a - c)^2 ≤ (ν^2 - 1) * a^2) : 0 < a ∧ a ≤ 2*c := by
  have hp : 0 < a := by
    by_contra! h
    have H := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ ν) h) hc.le
    nlinarith only [H,sq_pos_of_pos hc,sq_nonneg a,hd]
  have hq : (ν*a - c)^2 ≤ ((ν-1/2)*a)^2 := by
    rw [mul_pow]
    exact hd.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hu]) (sq_nonneg _))
  have hz : 0 ≤ (ν-1/2)*a := mul_nonneg (by linarith) hp.le
  exact ⟨hp,by linarith only [le_of_sq_le_sq hq hz]⟩

theorem slope_metric {m n d q l : ℝ} (hν : 1 ≤ ν) (hu : ν ≤ 5/4)
    (hm : 1 ≤ m) (hn : 1/2 ≤ n) (hl : 0 ≤ l)
    (hlo : m⁻¹ * l^2 ≤ q) (hhi : q ≤ m * l^2)
    (hc : (ν * (n*d))^2 ≤ (ν^2-1) * q) :
    |d| ≤ 5 * Real.sqrt m * Real.sqrt (ν-1) * l ∧
    (8*m)⁻¹ * l^2 ≤ q - (n*d)^2 ∧ q - (n*d)^2 ≤ m * l^2 := by
  have hm' : 0 < m := by linarith
  have hq : 0 ≤ q := le_trans (by positivity) hlo
  have hν' : 1 ≤ ν^2 := by nlinarith
  have ha := sq_nonneg (n*d)
  have hc' : ν^2 * (n*d)^2 ≤ (ν^2-1)*q := by rwa [← mul_pow]
  have ha' : (n*d)^2 ≤ (ν^2-1)*q := (le_mul_of_one_le_left ha hν').trans hc'
  have hv : 0 ≤ ν - 1 := sub_nonneg.mpr hν
  refine ⟨?_,?_,sub_le_self _ ha |>.trans hhi⟩
  · have hh : d^2 ≤ 4 * (n*d)^2 := by
      rw [mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_right (show 1/4 ≤ n^2 by nlinarith) (sq_nonneg d)]
    have hs : d^2 ≤ 25 * (ν-1) * (m*l^2) := by
      calc
        _ ≤ 4 * ((ν^2-1) * q) := hh.trans (by gcongr)
        _ = (4*(ν^2-1))*q := by ring
        _ ≤ 25 * (ν-1) * (m*l^2) :=
          mul_le_mul (by nlinarith only [mul_nonneg hv (sub_nonneg.mpr hu),hν])
            hhi hq (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hm'.le,Real.sq_sqrt hv]
    linarith only [hs]
  · have hh : 0 ≤ q - (n*d)^2 := by
      have hh' : q ≤ ν^2 * (q - (n*d)^2) := by nlinarith only [hc']
      exact nonneg_of_mul_nonneg_right (hq.trans hh') (by positivity : 0 < ν^2)
    have hq' := mul_le_mul_of_nonneg_right (show ν^2 ≤ 8 by nlinarith) hh
    rw [mul_inv_rev]
    linarith only [hq',hc',hlo]

theorem normal_speed {m n l : ℝ} (hm : 1 ≤ m) (hn : 0 < n) (hν : 1 ≤ ν)
    (h : m⁻¹ * l^2 ≤ ν^2 - 1) :
    n * l ≤ n * Real.sqrt m * Real.sqrt (ν^2 - 1) := by
  have hm' : 0 < m := by linarith
  have hν' : 0 ≤ ν^2-1 := by nlinarith
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hm'.le,Real.sq_sqrt hν']
  exact (inv_mul_le_iff₀ hm').mp h

end Curvature.Registration.GraphMetric
