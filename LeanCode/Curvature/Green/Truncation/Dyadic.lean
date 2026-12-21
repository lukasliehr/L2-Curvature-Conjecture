import Curvature.Green.Truncation.Strip

/-!
# Summing the adjacent strip estimates

Use the countable partition of the positive ray by half-open dyadic
intervals. Countable additivity avoids any choice of finite endpoints
and preserves the sharp constant of `st:green:truncation-bounds`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {S : ℝ}

section Partition

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {z : α → ℝ}

omit [MeasurableSpace α] in
theorem strip_disjoint (z : α → ℝ) :
    Pairwise (Function.onFun Disjoint (fun j : ℤ => strip z (2 ^ j / 2))) := by
  have hd (i j : ℤ) (hij : i < j) : Disjoint (strip z (2 ^ i / 2)) (strip z (2 ^ j / 2)) := by
    refine disjoint_left.mpr fun x hi hj => ?_
    have h : (2:ℝ) ^ (i+1) ≤ 2 ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num),zpow_one] at h
    linarith [show z x ≤ 2*(2 ^ i/2) from hi.2,show 2 ^ j/2 < z x from hj.1]
  intro i j hij
  rcases hij.lt_or_gt with h|h
  · exact hd i j h
  · exact (hd j i h).symm

theorem dyadic_sum (hz : ∀ x, 0 ≤ z x) (hm : Measurable z)
    (F G : α → ℝ≥0∞) (C : ℝ≥0∞) (hF : ∀ x, z x = 0 → F x = 0)
    (h : ∀ a : ℝ, 0 < a → (∫⁻ x in strip z a, F x ∂μ) ≤
      C * ∫⁻ x in strip z (a/2), G x ∂μ) :
    (∫⁻ x, F x ∂μ) ≤ C * ∫⁻ x, G x ∂μ := by
  let A (i : ℤ) := strip z (2 ^ i)
  let B (i : ℤ) := strip z (2 ^ i / 2)
  have he : (⋃ i, A i).indicator F = F := by
    apply indicator_eq_self.mpr
    intro x hx
    have hp : 0 < z x := (hz x).lt_of_ne (fun he => hx (hF x he.symm))
    obtain ⟨i,hi⟩ := exists_mem_Ioc_zpow hp (show (1:ℝ) < 2 by norm_num)
    rw [zpow_add₀ (by norm_num),zpow_one,mul_comm] at hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hA : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion fun _ => measurableSet_Ioc.preimage hm
  have hB (i) : MeasurableSet (B i) := measurableSet_Ioc.preimage hm
  have h₁ : ∫⁻ x, F x ∂μ = ∫⁻ x in ⋃ i, A i, F x ∂μ := by
    rw [← lintegral_indicator hA,he]
  refine h₁.trans_le ((lintegral_iUnion_le A F).trans ?_)
  refine (ENNReal.tsum_le_tsum (fun i : ℤ => h (2^i) (by positivity))).trans ?_
  rw [ENNReal.tsum_mul_left,← lintegral_iUnion hB (strip_disjoint z)]
  exact mul_le_mul_right (lintegral_mono' (Measure.restrict_le_self) le_rfl) _

end Partition

theorem scalar_weight (h : SobolevBound hg S) {f : Source hg} (hf : UnitSource f)
    {U z d : M → ℝ} (hu : ⇑(inverse h f).value =ᵐ[volumeMeasure hg] U)
    (u : Space h) (hq : ⇑u.value =ᵐ[volumeMeasure hg] fun x => z x ^ 2)
    (hz : ∀ x, 0 ≤ z x) (hm : Measurable z)
    (hd : ∀ᵐ x ∂volumeMeasure hg, ‖u.differential x‖ ^ 2 ≤ 4 * z x ^ 2 * d x ^ 2) :
    eLpNorm (fun x => U x * z x) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (16 / Real.sqrt 3 * S ^ 3) * eLpNorm d 2 (volumeMeasure hg) := by
  have hs := h.1
  let C := 16 / Real.sqrt 3 * S ^ 3
  have hc : 0 ≤ C := by unfold C; positivity
  have hC : ENNReal.ofReal (256/3 * S^6) = ENNReal.ofReal C ^ 2 := by
    rw [← ENNReal.ofReal_pow hc]
    congr 1
    unfold C
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
    ring
  have hh := dyadic_sum hz hm (fun x => ‖U x * z x‖ₑ ^ 2) (fun x => ‖d x‖ₑ ^ 2)
    (ENNReal.ofReal (256/3 * S^6)) (fun x hx => by simp [hx])
    (fun _ ha => strip_weight h hf hu u hq hz hm hd ha)
  rw [hC] at hh
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  refine (ENNReal.rpow_le_rpow hh (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),one_div]
  have he := ENNReal.pow_rpow_inv_natCast (by decide : (2:ℕ) ≠ 0) (ENNReal.ofReal C)
  simp only [Nat.cast_ofNat] at he
  rw [he]

end Curvature.Green
