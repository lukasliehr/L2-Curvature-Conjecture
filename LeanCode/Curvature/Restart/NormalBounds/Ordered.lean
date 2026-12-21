import Curvature.Restart.NormalBounds.Chart

/-!
# From multi-indices to ordered arrays

For Step 2 of Lemma 133.16 there are exactly 3ᵐ ordered words at
order m. Each is one of the partial derivatives on the same smaller
open target. The conversion therefore costs the square root of 3ᵐ.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Harmonic (X metricMatrix volumeMeasure)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

theorem ordered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N m : ℕ} (i : Fin (N+1)) {u : X → E}
    (hs : ContDiffOn ℝ ∞ u (Ω i)) (hu : MemW (Ω i) (m+2) 2 u)
    {x : X} (hx : x ∈ Ω i) :
    ‖D m u x‖ ≤ 3^((m:ℝ)/2) * arrayConstant * (Wnorm (Ω i) (m+2) 2 u).toReal := by
  let C := arrayConstant * (Wnorm (Ω i) (m+2) 2 u).toReal
  have hc : 0 ≤ C := mul_nonneg (zero_le_one.trans ClassicalLapse.one_le_arrayConstant)
    ENNReal.toReal_nonneg
  have he (σ : Weighted.StringIndex m) : ‖D m u x σ‖ ≤ C := by
    have hh := Sobolev.directional_perm (Ω i).isOpen (hs.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
      (show (Weighted.directions σ).length ≤ m by simp [Weighted.directions])
      (Weighted.directions_perm σ) hx
    change ‖Sobolev.directional (Weighted.directions σ) u x‖ ≤ C
    rw [hh]
    exact ClassicalLapse.smooth_arrays i hs hu (Weighted.degree_multiplicity σ).le hx
  rw [mul_assoc]
  change ‖D m u x‖ ≤ 3 ^ ((m:ℝ)/2) * C
  apply le_of_sq_le_sq _ (by positivity)
  rw [D_sq,mul_pow,Real.rpow_div_two_eq_sqrt _ (by norm_num),Real.rpow_natCast,
    pow_right_comm,Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum fun σ _ => pow_le_pow_left₀ (norm_nonneg _) (he σ) 2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Weighted.StringIndex m) = 3^m by simp [Weighted.StringIndex]]
  push_cast
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    {A : Atlas M N} {g k : BilinearField I M} {n : M → ℝ} {U : ℕ → ℝ}

theorem chart_bound (hU : ∀ q, 0 ≤ U q)
    (hs : ∀ i, ContDiffOn ℝ ∞ (A.form g i) (Ω i) ∧ ContDiffOn ℝ ∞ (A.form k i) (Ω i) ∧
      ContDiffOn ℝ ∞ (A.scalar n i) (Ω i))
    (hm : ∀ q i, MemW (Ω i) q 2 (A.first g i) ∧ MemW (Ω i) q 2 (A.form k i) ∧
      MemW (Ω i) q 2 (A.df n i))
    (hz : ∀ q i, Wnorm (Ω i) q 2 (A.first g i) + Wnorm (Ω i) q 2 (A.form k i) +
      Wnorm (Ω i) q 2 (A.df n i) ≤ ENNReal.ofReal (U q)) :
    ChartBound A g k n U := by
  refine ⟨hU,hs,hm,hz,fun m i x hx => ?_⟩
  have h₁ : ContDiffOn ℝ ∞ (A.first g i) (Ω i) :=
    (contDiffOn_piLp 2).mpr fun _ =>
      ((hs i).1.fderiv_of_isOpen (Ω i).isOpen (by simp)).clm_apply contDiffOn_const
  have h₃ : ContDiffOn ℝ ∞ (A.df n i) (Ω i) :=
    (contDiffOn_piLp 2).mpr fun _ =>
      ((hs i).2.2.fderiv_of_isOpen (Ω i).isOpen (by simp)).clm_apply contDiffOn_const
  obtain ⟨hg,hk,hn⟩ := hm (m+2) i
  have hh := ENNReal.toReal_le_of_le_ofReal (hU _) (hz (m+2) i)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hg.2.2.ne,hk.2.2.ne⟩) hn.2.2.ne,
    ENNReal.toReal_add hg.2.2.ne hk.2.2.ne] at hh
  refine (add_le_add (add_le_add (ordered i h₁ hg hx) (ordered i (hs i).2.1 hk hx))
    (ordered i h₃ hn hx)).trans ?_
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by positivity) (zero_le_one.trans ClassicalLapse.one_le_arrayConstant))

end Curvature.Restart.NormalBounds
