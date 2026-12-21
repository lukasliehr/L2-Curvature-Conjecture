import Curvature.Initial.ForcedStrip.VectorTrace.Plane.Basic
import Curvature.Initial.ForcedStrip.Norms.Fourier
import Curvature.Parabolic.Fourier.Operators
import Curvature.Parabolic.Graph.CoefficientMap.Words
import Curvature.Weighted.WeakCalculus.Classical

/-!
# The ordered planar Hessian on horizontal classes

Proposition 49.20, `st:initial-angular:vector-trace-prop`. The two
coordinate multipliers each carry the factor 2πi. Identify each
ordered derivative with its classical counterpart by testing the
smooth representative, with no global assumption on its derivatives.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal ContDiff Real Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Parabolic (Multiplier)
open Parabolic.Graph (Plane)
open Sobolev (L2Class axis weight symbol Hs HasWeakDeriv)
open Norms (Horizontal Represents size)

namespace Planar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem symbol_pair (i j : Fin 2) (ξ : Plane) :
    symbol [axis i,axis j] ξ = (↑(-(2 * π * ξ i) * (2 * π * ξ j) : ℝ) : ℂ) := by
  simp only [symbol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,axis,
    EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul]
  push_cast
  linear_combination 4 * (π:ℂ)^2 * (ξ i:ℂ) * (ξ j:ℂ) * Complex.I_sq

theorem multiplier (i j : Fin 2) : Multiplier 2 0 (symbol [axis i,axis j]) := by
  refine ⟨(Sobolev.continuous_symbol _).measurable,fun ξ => ?_⟩
  have he (k : Fin 2) : |2 * π * ξ k| ≤ weight ξ := by
    refine le_of_sq_le_sq ?_ (Sobolev.weight_pos _).le
    rw [sq_abs,Sobolev.weight_sq_coordinates]
    exact (Finset.single_le_sum (f := fun l => (2 * π * ξ l)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)
  rw [symbol_pair,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,sub_zero,Real.rpow_two,sq]
  exact mul_le_mul (he i) (he j) (abs_nonneg _) (Sobolev.weight_pos _).le

def R (i j : Fin 2) : Horizontal 2 →L[ℂ] Horizontal 0 := (multiplier i j).op ℂ

theorem R_bound (i j : Fin 2) (v : Horizontal 2) : ‖R i j v‖ ≤ ‖v‖ :=
  (multiplier i j).norm_apply_le v

theorem R_frequency (i j : Fin 2) (v : Horizontal 2) :
    (R i j v).frequency =ᵐ[volume] fun ξ => symbol [axis i,axis j] ξ • v.frequency ξ :=
  (multiplier i j).frequency v

theorem R_weak (i j : Fin 2) (v : Horizontal 2) :
    HasWeakDeriv volume ⊤ [axis i,axis j] (Hs.physical (by norm_num) v)
      (Hs.zeroEquiv 2 ℂ (R i j v)) := by
  rw [← Hs.physical_zero,Sobolev.weakDeriv_iff_fourier]
  refine ((Hs.fourier_physical le_rfl _).trans (R_frequency i j v)).trans ?_
  filter_upwards [Hs.fourier_physical (by norm_num) v] with ξ h
  rw [h]

theorem physical {f : Plane → ℂ} {v : Horizontal 2} (hv : Represents f v) :
    ⇑(Hs.physical (by norm_num) v) =ᵐ[volume] f :=
  Norms.physical (hv.lower (by norm_num : (0:ℝ) ≤ 2))

theorem R_classical {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {v : Horizontal 2}
    (hv : Represents (fun y => (f y : ℂ)) v) (i j : Fin 2) :
    ⇑(Hs.zeroEquiv 2 ℂ (R i j v)) =ᵐ[volume] fun y => ((partial₂ i j f y : ℝ) : ℂ) := by
  have hd : HasWeakDeriv volume ⊤ [axis i,axis j] (Complex.ofRealCLM ∘ f)
      (Sobolev.directional [axis i,axis j] (Complex.ofRealCLM ∘ f)) :=
    Sobolev.directional_weak (m := 2)
      ((Complex.ofRealCLM.contDiff.comp hf).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn le_rfl
  rw [Parabolic.Graph.Coefficient.directional_post Complex.ofRealCLM hf] at hd
  have he := ((R_weak i j v).congr (ae_restrict_of_ae (physical hv)) EventuallyEq.rfl).unique hd
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  exact he

theorem value_norm {f : Plane → ℝ} {v : Horizontal 0}
    (he : ⇑(Hs.zeroEquiv 2 ℂ v) =ᵐ[volume] fun y => (f y : ℂ)) :
    eLpNorm f 2 volume = ‖v‖ₑ := by
  rw [← ofReal_norm,← (Hs.zeroEquiv 2 ℂ).norm_map v,ofReal_norm,Lp.enorm_def,
    eLpNorm_congr_ae he]
  exact eLpNorm_congr_norm_ae (.of_forall fun y => (Complex.norm_real (f y)).symm)

theorem partial_norm {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) {v : Horizontal 2}
    (hv : Represents (fun y => (f y : ℂ)) v) (i j : Fin 2) :
    eLpNorm (partial₂ i j f) 2 volume = ‖R i j v‖ₑ :=
  value_norm (R_classical hf hv i j)

end Planar
end Curvature.Initial.ForcedStrip.VectorTrace
