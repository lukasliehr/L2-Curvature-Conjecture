import Curvature.Weighted.Elliptic.Low.Height

/-!
# Weighted height and the continuous atlas representative

Use a common bound for the partition members and convert the weight
on each of their supports. The sum is the unique continuous version of
the original class.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace CoreAtlas
variable (A : CoreAtlas M) {δ : ℝ} {u : M → ℝ} {z : A.Index → X → ℝ}

theorem weight_multiplier (hd : δ ≤ 0) : ∃ C : A.Index → ℝ≥0∞, (∀ q, C q < ⊤) ∧
    ∀ q, ∀ p ∈ tsupport (A.ζ q), ENNReal.ofReal (A.w p ^ (-δ)) ≤
      C q * ENNReal.ofReal (weight (A.chart q p) ^ (-δ)) := by
  choose C hC hc using fun q => A.weight_ratio q (-δ)
  refine ⟨C,hC,fun q p hp => (hc q p hp).1.trans (mul_le_mul_right ?_ _)⟩
  apply ENNReal.ofReal_le_ofReal
  refine Real.rpow_le_rpow (A.coordinateWeight_pos q _).le ?_ (neg_nonneg.mpr hd)
  cases q with
  | inl i => exact le_rfl
  | inr j => exact weight_ge_one _

theorem height_sum (hd : δ ≤ 0) : ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {u : M → ℝ} {z : A.Index → X → ℝ} {B : ℝ≥0∞},
    (∀ q, Continuous (z q)) → (∀ q, z q =ᵐ[volume] A.scalarPiece u q) →
    (∀ q x, ENNReal.ofReal (weight x ^ (-δ)) * ‖z q x‖ₑ ≤ B) →
    A.height δ (A.assemble z) ≤ C * B := by
  obtain ⟨C,hC,hc⟩ := A.weight_multiplier hd
  refine ⟨∑ q, C q,ENNReal.sum_lt_top.mpr (fun q _ => hC q),fun {u z B} hz he hb =>
    iSup_le fun p => ?_⟩
  have heq : A.assemble z p = ∑ q, A.pull q (z q) p := rfl
  rw [heq,Finset.sum_mul]
  refine (mul_le_mul_right (enorm_sum_le _ _) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases hp : p ∈ tsupport (A.ζ q)
  · rw [pull,indicator_of_mem (A.support_source q hp),Function.comp_apply]
    refine (mul_le_mul_left (hc q p hp) _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right (hb q _) _
  · have hh : A.pull q (z q) p = 0 := by
      by_contra hn
      exact hp (A.pull_support q (hz q) (he q) (subset_tsupport _ hn))
    rw [hh,enorm_zero,mul_zero]
    exact zero_le

variable [MeasurableSpace M] [BorelSpace M]

theorem assemble_ae (hg : IsRiemannian I g) (he : ∀ q, z q =ᵐ[volume] A.scalarPiece u q) :
    A.assemble z =ᵐ[Harmonic.volumeMeasure hg] u := by
  refine Hilbert.ManifoldEnergy.ae_of_charts hg fun c hc => ?_
  have h := A.assemble_chart_ae hc he
  rw [A.assemble_scalarPiece] at h
  exact h

omit [ConnectedSpace M] [T2Space M] in
theorem continuous_unique {u v : M → ℝ} (hu : Continuous u) (hv : Continuous v)
    (he : u =ᵐ[Harmonic.volumeMeasure hg] v) : u = v := by
  letI : (Harmonic.volumeMeasure hg).IsOpenPosMeasure :=
    ⟨fun _ ho hn => (Coarea.volume_open_pos (EuclideanSpace.basisFun (Fin 3) ℝ) hg ho hn).ne'⟩
  exact (hu.ae_eq_iff_eq _ hv).mp he

theorem continuous_bound (hg : IsRiemannian I g) (hd : δ ∈ Ico (-1/2:ℝ) 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {u}, A.MemScalar 2 δ u →
      ∃! v : M → ℝ, Continuous v ∧ v =ᵐ[Harmonic.volumeMeasure hg] u ∧
        A.height δ v ≤ C * A.scalarNorm 2 δ u ∧ A.Vanishes v := by
  obtain ⟨D,hD,h⟩ := A.piece_estimates hd
  obtain ⟨B,hB,hb⟩ := A.height_sum hd.2.le
  refine ⟨B * D,ENNReal.mul_lt_top hB hD,fun {u} hu => ?_⟩
  choose z hz he hc _ using h hu
  have h₀ : Continuous (A.assemble z) :=
    continuous_finsetSum _ fun q _ => A.pull_continuous q (hz q) (he q)
  have he' := A.assemble_ae hg he
  have hi := hb hz he hc
  rw [← mul_assoc] at hi
  have ht := hi.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hB hD) hu.2)
  exact ⟨_,⟨h₀,he',hi,A.decay hd.2 ht⟩,
    fun _ hv => continuous_unique hv.1 h₀ (hv.2.1.trans he'.symm)⟩

end CoreAtlas
end Curvature.Weighted.Elliptic
