import Curvature.Initial.Antipodal.Derivative

/-!
# Directional derivative in spatial L²
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace ContDiff
noncomputable section

namespace Curvature.Initial.Antipodal
open Angular (Sphere Space)
open ScalarAssembly
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)
open FIO (Scalar)

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {ha : A1 u R₀}
    {U H ε : ℝ} {W : Window}

structure Estimate (a : Phase g u R₀) (ha : A1 u R₀) (U H ε : ℝ) (W : Window) : Prop where
  main_nonneg : 0 ≤ U
  error_nonneg : 0 ≤ H * ε
  control : ∀ v, Control a ha U H ε (W.input v)

namespace Estimate
variable (h : Estimate a ha U H ε W)

def linear : W.X →ₗ[ℂ] Scalar where
  toFun v := (h.control v).mem.toLp _
  map_add' v w := by
    refine Lp.ext (((h.control (v+w)).mem.coeFn_toLp).trans ?_)
    rw [map_add,map_add]
    exact (((h.control v).mem.coeFn_toLp.add
      (h.control w).mem.coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c v := by
    refine Lp.ext (((h.control (c • v)).mem.coeFn_toLp).trans ?_)
    rw [map_smul,map_smul]
    exact ((h.control v).mem.coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm

theorem linear_norm (v : W.X) : ‖h.linear v‖ ≤ U * ‖v‖ :=
  norm_le (f := W.input v) (h.control v).mem h.main_nonneg (h.control v).main

def op : W.X →L[ℂ] Scalar := h.linear.mkContinuous U h.linear_norm

theorem op_norm (v : W.X) : ‖h.op v‖ ≤ U * ‖v‖ :=
  h.linear_norm v

theorem op_ae (v : W.X) : ⇑(h.op v) =ᵐ[volume] a.M plus (W.input v) :=
  (h.control v).mem.coeFn_toLp

def error (v : W.X) (j : Fin 3) : Scalar :=
  ((h.control (W.radial v)).error_mem j).toLp _

theorem error_ae (v : W.X) (j : Fin 3) :
    ⇑(h.error v j) =ᵐ[volume] a.T plus (defect_bounded a ha j) (W.input (W.radial v)) :=
  ((h.control (W.radial v)).error_mem j).coeFn_toLp

def remainder (e : Space) (v : W.X) : Scalar := ∑ j, (e j : ℂ) • h.error v j

theorem remainder_norm {e : Space} (he : ‖e‖ = 1) (v : W.X) :
    ‖h.remainder e v‖ ≤ 3 * W.R * H * ε * ‖v‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 3, H * ε * (W.R * ‖v‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul,Complex.norm_real]
      have hv := h.control (W.radial v)
      exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le e j).trans_eq he)).trans
        ((norm_le (hv.error_mem j) h.error_nonneg (hv.error j)).trans
          (mul_le_mul_of_nonneg_left (W.radial_norm v) h.error_nonneg))
    _ = _ := by simp; ring

theorem remainder_ae (e : Space) (v : W.X) :
    ⇑(h.remainder e v) =ᵐ[volume] fun x =>
      ∑ j, (e j : ℂ) * a.T plus (defect_bounded a ha j) (W.input (W.radial v)) x := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (h.error_ae v),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (e j : ℂ) (h.error v j))] with x he hc
  simp only [hc,he,Pi.smul_apply,smul_eq_mul]

set_option maxHeartbeats 600000 in
theorem directional (e : Space) (t : ℝ) (v : W.X) {v' : W.X}
    (hv' : ⇑v'.val =ᵐ[volume] fun ξ => ((⟪e,ξ⟫_ℝ - t : ℝ) : ℂ) * v.val ξ) :
    (fun x => fderiv ℝ (a.M plus (W.input v)) x e) =ᵐ[volume]
      fun x => Complex.I * (h.op v' + (t : ℂ) • h.op v + h.remainder e v : Scalar) x := by
  filter_upwards [h.op_ae v,h.op_ae v',h.remainder_ae e v,Lp.coeFn_smul (t : ℂ) (h.op v),
    Lp.coeFn_add (h.op v') ((t:ℂ) • h.op v),
    Lp.coeFn_add (h.op v' + (t:ℂ) • h.op v) (h.remainder e v)] with x hw hw' hr hs h₁ h₂
  simp only [h₂,Pi.add_apply,hr,h₁,hs,Pi.smul_apply,smul_eq_mul,hw,hw']
  have hx := congrArg (fun f => a.M plus f x) (W.shift v e t hv')
  simp only [map_sum,map_add,map_smul,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx
  conv_lhs => rw [← Sobolev.sum_coord_axis e,map_sum]
  simp only [map_smul,Window.partial_eq a ha,Complex.real_smul,mul_add,
    Finset.sum_add_distrib,← hx,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end Estimate
end Curvature.Initial.Antipodal
