import Curvature.WaveAtlas.Restricted
import Curvature.WaveAtlas.Cut.Cutoffs
import Curvature.WaveAtlas.CutoffEstimates
import Curvature.Extension.Classical.Boundary.Seed.Interpolation

/-!
# Low-order input to the fill estimates

For `st:fd203-3:cut` the first three caps use just the mixed
bound. Higher-order bounds use the corresponding supplied value.
The end has its full weight and the original core balls use a
uniform upper bound on the same weights.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (unweightedNorm weightedNorm exterior)
open Extension.Classical.Boundary (unweighted_mono)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

theorem core_weighted (hR : 1 ≤ R) (hr : r ≤ 1) {s : ℕ} {δ : ℝ}
    (hs : (s:ℝ) - δ - 3/2 ≤ 1) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) :
    weightedNorm (Weighted.ball (2*r)) s δ f ≤
      ENNReal.ofReal (R+4) * unweightedNorm (Weighted.ball (2*r)) s f := by
  let U := Weighted.ball (2*r)
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.weightedNorm_sq,mul_pow,Weighted.unweightedNorm_sq,Weighted.normSq,
    Weighted.unweightedSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ zero_le
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  rw [Weighted.weightedPartial,norm_smul,Real.norm_of_nonneg (Weighted.factor_pos ..).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hh : Weighted.exponent δ α.val ≤ 1 := by
    have hh : (Weighted.degree α.val:ℝ) ≤ s := by exact_mod_cast Weighted.mem_indices.mp α.property
    unfold Weighted.exponent
    linarith
  have he := (Real.rpow_le_rpow_of_exponent_le (Weighted.weight_ge_one x) hh).trans_eq
    (Real.rpow_one _)
  refine he.trans (Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩)
  nlinarith [show ‖x‖ < 2*r from hx,norm_nonneg x]

def capValue (M : ℝ) (B : ℕ → ℝ) (j : ℕ) := if j ≤ 2 then 2*M else B j

theorem capValue_low (M : ℝ) (B : ℕ → ℝ) {j : ℕ} (hj : j ≤ 2) :
    capValue M B j = 2*M := if_pos hj

namespace Input

variable [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    (P : Input L A Λ M B) (α : A)

theorem weighted_initial (i : L.Patches) :
    weightedNorm (Domains.D r R i) 2 (-1/2) (deviation (L.θ i) (P.g α)) +
      weightedNorm (Domains.D r R i) 1 (-3/2) (array (L.θ i) (P.k α)) ≤
      ENNReal.ofReal ((R+4)*M) := by
  have hp := L.R_ge
  rw [ENNReal.ofReal_mul (by linarith : 0 ≤ R+4)]
  cases i with
  | none =>
    refine le_trans (b := L.mixedSize (P.g α) (P.k α)) (le_self_add.trans le_self_add)
      ((P.mixed α).exterior.trans (le_mul_of_one_le_left zero_le
        (ENNReal.one_le_ofReal.mpr (by linarith))))
  | some i =>
    refine le_trans ?_ (mul_le_mul_right ((P.mixed α).core i) _)
    rw [Layout.coreSize,mul_add]
    refine add_le_add ?_ ?_
    · exact (core_weighted hp L.r_mem.2 (s := 2) (δ := -1/2) (by norm_num) _).trans
        (mul_le_mul_right (unweighted_mono _ _ (by norm_num : 2 ≤ 3)) _)
    · exact (core_weighted hp L.r_mem.2 (s := 1) (δ := -3/2) (by norm_num) _).trans
        (mul_le_mul_right (unweighted_mono _ _ (by norm_num : 1 ≤ 2)) _)

theorem order_two (i : L.Patches) :
    higherSize (Domains.D r R i) (L.θ i) (P.g α) (P.k α) 2 ≤ ENNReal.ofReal (2*M) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  cases i with
  | none =>
    refine le_trans ?_ (((P.mixed α).exterior).trans (le_mul_of_one_le_left zero_le
      (by norm_num : (1:ℝ≥0∞) ≤ 2)))
    rw [Layout.mixedSize,add_assoc (_ + _)]
    exact le_add_self
  | some i =>
    refine le_trans ?_ (mul_le_mul_right ((P.mixed α).core i) _)
    rw [Layout.coreSize,mul_add]
    obtain ⟨hf,_,_⟩ := P.regular_array α (L.core_atlas i.val) (core_target L i.val)
    have hh := Spatial.gradient hf 2
    rw [gradient_deviation] at hh
    exact add_le_add hh (le_mul_of_one_le_left zero_le (by norm_num))

theorem unweighted_initial (i : L.Patches) (j : ℕ) :
    higherSize (Domains.D r R i) (L.θ i) (P.g α) (P.k α) j ≤
      ENNReal.ofReal (capValue M B j) := by
  unfold capValue
  split
  · rename_i h
    exact (add_le_add (unweighted_mono _ _ h) (unweighted_mono _ _ h)).trans
      (P.order_two α i)
  · exact P.orders α i j

end Input
end Curvature.WaveAtlas
