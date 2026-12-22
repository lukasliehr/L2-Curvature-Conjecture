import Curvature.Initial.PhysicalSeed.Result
import Curvature.Initial.PacketInput.Basic

/-!
# Round square-sum norm for the scalar comparison

For `st:initial-bounds:selected-phase:geometry`, the pointwise
operator bounds control each of the 2ʲ entries of the jth
round derivative. Taking square roots for j ≤ 2 costs at
most a factor two, including the empty tensor.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedBase
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q)
open Bounds (GraphData Φ deviation)
open PacketInput (Parameters Base)
open SelectedAngular (roundSize globalSize secondSize)
open ScalarAssembly (A1 A2 A3 Comparison kappa roundC2)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open CapArea (frame)
open Coercivity (size jet)

private theorem square_sum {j : ℕ} (hj : j ≤ 2) (f : Sphere → ℝ)
    (w : Sphere) {K : ℝ≥0∞}
    (h : ∀ a : Fin j → Fin 2, ‖jet f j w.val (fun i => (frame w (a i)).val)‖ₑ ≤ K) :
    ENNReal.ofReal (size f j w) ≤ 2 * K := by
  by_cases hk : K = ⊤
  · simp [hk]
  rw [← ENNReal.ofReal_toReal hk,← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine le_trans (b := ∑ _ : Fin j → Fin 2, K.toReal ^ 2)
    (Finset.sum_le_sum fun a _ => ?_) ?_
  · have hh := ENNReal.toReal_mono hk (h a)
    rw [toReal_enorm,Real.norm_eq_abs] at hh
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hh 2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (sq_nonneg _)

variable {u : Seed} (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ u) (x : Space)
local notation "F" => fun w => u (x,w)

theorem value :
    (⨆ w, ENNReal.ofReal (size F 0 w)) ≤ 2 * (⨆ w, ‖u (x,w)‖ₑ) := by
  refine iSup_le fun w => square_sum (by decide) _ _ (fun a => ?_)
  rw [Coercivity.jet_zero]
  exact le_iSup (fun v => ‖u (x,v)‖ₑ) w

include hs

theorem first :
    (⨆ w, ENNReal.ofReal (size F 1 w)) ≤ 2 * (⨆ w, ‖Optical.angular u w x‖ₑ) := by
  refine iSup_le fun w => square_sum (by decide) _ _ (fun a => ?_)
  rw [Coercivity.jet_first]
  change ‖Coercivity.angularD (fun z => u (x,z)) w (frame w (a 0))‖ₑ ≤ _
  rw [SeedChart.gradient_angular hs]
  refine le_trans ?_ (le_iSup (fun v => ‖Optical.angular u v x‖ₑ) w)
  rw [enorm_le_iff_norm_le]
  exact ((Optical.angular u w x).le_opNorm _).trans_eq (by rw [(frame w).norm_eq_one,mul_one])

theorem second :
    (⨆ w, ENNReal.ofReal (size F 2 w)) ≤ 2 * (⨆ w, secondSize u w x) := by
  refine iSup_le fun w => square_sum (by decide) _ _ (fun a => ?_)
  have he : (fun i => (frame w (a i)).val) = ![(frame w (a 0)).val,(frame w (a 1)).val] := by
    funext j
    fin_cases j <;> rfl
  rw [he,(AngularChain.scalar (SeedChart.angular_smooth hs x w) _ _).2]
  refine le_trans ?_ (le_iSup (fun v => secondSize u v x) w)
  exact le_iSup₂_of_le (frame w (a 0)) ((frame w).norm_eq_one _)
    (le_iSup₂_of_le (frame w (a 1)) ((frame w).norm_eq_one _) le_rfl)

theorem round : roundC2 F ≤ 2 * roundSize u x := by
  rw [roundC2,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
    roundSize,mul_add,mul_add]
  exact add_le_add (add_le_add (value x) (first hs x)) (second hs x)

end Curvature.Initial.SelectedBase
