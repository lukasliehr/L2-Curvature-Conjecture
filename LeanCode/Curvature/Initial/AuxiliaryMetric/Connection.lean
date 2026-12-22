import Curvature.Initial.AuxiliaryMetric.Gradient

/-!
# Full-space connection coefficients

The connection is estimated directly using the ellipticity of
the normalized input. No continuation interval or small graph
perturbation is assumed. The first Sobolev norm agrees with the
ordered square sum including the zeroth order.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AuxiliaryMetric
open Annulus (CutoffInput Parameters)
open Annulus.Defects (Conclusion comparison)
open Extension.Classical (Choices Setup MatArray Matrix3 entries)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form)
open Sobolev (classicalGradient)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open FirstOrder.Metric (G metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open TrialCurvature (gamma_algebra inv_derivative first_entry second_entry)
open Sobolev (axis)
open LowConnection (derivativeCost globalCost)

variable {c : Choices} {S : Setup c} {p : Parameters S} {C : ℝ} {T : ℕ → ℝ}
    {D : CutoffInput p}
local notation "ε" => D.d.η.toReal

theorem symbols_smooth (D : CutoffInput p) : ContDiff ℝ ∞ (Low.symbols D.g) := by
  have ht := (Local.of_radius D.graph_data).patch
  have hc := contDiffOn_univ.mp ht.chart.smooth_christoffel
  refine (contDiff_piLp 2).mpr ?_
  rintro ⟨i,j,k⟩
  have he (x : Ambient) : Low.symbols D.g x (i,j,k) =
      Chart.christoffel (RicciCoordinates.field D.g) x (axis j) (axis k) i :=
    RicciCoordinates.Γ_chart ht.metric₂ D.smooth_metric.contDiffOn (mem_univ x) i j k
  simp_rw [he]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((hc.clm_apply contDiff_const).clm_apply contDiff_const)

theorem symbol_bound (D : CutoffInput p) (x : Ambient) :
    ‖Low.symbols D.g x‖ ≤ 54 * partialLength D.g x := by
  have hh (i : Fin 3 × Fin 3 × Fin 3) : |Low.symbols D.g x i| ≤ 9 * partialLength D.g x :=
    (ConnectionTrace.Γ_bound D.g x (D.positive x) (fun v => (D.comparison x v).1)
      i.1 i.2.1 i.2.2).trans_eq (by unfold partialLength; norm_num)
  have hp : 0 ≤ partialLength D.g x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine le_trans (b := ∑ _ : Fin 3 × Fin 3 × Fin 3, (9*partialLength D.g x)^2)
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh _) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [sq_nonneg (partialLength D.g x)]

theorem symbols_compact (D : CutoffInput p) : HasCompactSupport (Low.symbols D.g) := by
  refine HasCompactSupport.of_support_subset_isCompact (compact D) ?_
  intro x hx
  refine subset_closure (show x ∈ Function.support (grad D.g) from ?_)
  intro hh
  have hv := symbol_bound D x
  simp only [partialLength,hh,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,Real.sqrt_zero,mul_zero] at hv
  exact hx (norm_le_zero_iff.mp hv)

theorem h1_eq (D : CutoffInput p) :
    H1real (Low.symbols D.g) = Low.symbolH1 D.g := by
  suffices hh : H1real (Low.symbols D.g) ^ 2 = Low.symbolH1 D.g ^ 2 from
    le_antisymm ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp hh.le)
      ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp hh.ge)
  rw [Bounds.VerticalTrace.real_energy ((symbols_smooth D).of_le (by simp)) (symbols_compact D)]
  conv_rhs => rw [Low.symbolH1,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem symbol_partial (D : CutoffInput p) (x : Ambient) (a i j k : Fin 3) :
    |RicciCoordinates.part a (Γ D.g i j k) x| ≤
      162 * partialLength D.g x ^ 2 + 9 * secondPartialLength D.g x := by
  have hi (i j : Fin 3) : |(D.g x)⁻¹ i j| ≤ 2 :=
    (ConnectionTrace.matrix_entry _ _ _).trans
      (ConnectionTrace.inv_bound (D.positive _) (fun v => (D.comparison _ v).1))
  rw [(Local.of_radius D.graph_data).patch.metric₂.Γ_part (mem_univ x),RicciCoordinates.dG]
  refine (abs_add_le ..).trans ((add_le_add
    (gamma_algebra (inv_derivative hi (first_entry D.g x) a) (first_entry D.g x) _ _ _)
    (gamma_algebra hi (second_entry D.g x a) _ _ _)).trans_eq ?_)
  ring

theorem symbol_gradient (D : CutoffInput p) (x : Ambient) :
    ‖classicalGradient (Low.symbols D.g) x‖ ≤
      1458 * partialLength D.g x ^ 2 + 81 * secondPartialLength D.g x := by
  let B := 162 * partialLength D.g x ^ 2 + 9 * secondPartialLength D.g x
  have hh (a : Fin 3) (i : Fin 3 × Fin 3 × Fin 3) :
      |classicalGradient (Low.symbols D.g) x a i| ≤ B := by
    let L : Low.Symbols →L[ℝ] ℝ := EuclideanSpace.proj i
    have hb := L.hasFDerivAt.comp x
      ((symbols_smooth D).differentiable (by simp) x).hasFDerivAt
    have he := DFunLike.congr_fun hb.fderiv (axis a)
    exact (congrArg abs he.symm).trans_le (symbol_partial D x a i.1 i.2.1 i.2.2)
  have he : 0 ≤ secondPartialLength D.g x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine le_trans (b := ∑ _ : Fin 3, ∑ _ : Fin 3 × Fin 3 × Fin 3, B ^ 2)
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh a i) 2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,B]
  exact le_of_eq (by ring)

end Curvature.Initial.AuxiliaryMetric
