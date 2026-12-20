import Curvature.Calculus.PowerSeries.Powers
import Curvature.Calculus.SmoothLimits
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Termwise differentiation in a unital real Banach algebra

Part 2, Lemma 7.7 (`st:fm007-1:power-series`). The coefficients are
real scalars. No commutativity or normalization of the unit is needed.
A shifted geometric majorant controls every derivative in its operator
norm on any smaller closed ball.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.PowerSeries

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {ρ R : ℝ} {c : ℕ → ℝ}

/-- The shift by the order removes the derivative terms which vanish.
This argument uses a single bound for the weighted coefficients. -/
theorem derivative_majorant (hρ : 0 < ρ) (hc : Summable (fun n ↦ |c n| * ρ ^ n))
    (hR : 0 < R) (hRρ : R < ρ) (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    Summable (fun n ↦ |c n| * ((n.descFactorial k : ℝ) * M * R ^ (n-k))) := by
  let S := ∑' n, |c n| * ρ ^ n
  have hq : ‖R / ρ‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hρ]
    exact hRρ
  have h := (summable_descFactorial_mul_geometric_of_norm_lt_one k hq).mul_left
    (S * M / ρ ^ k)
  apply (summable_nat_add_iff k).mp
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) h
  have hb : |c (n+k)| * ρ ^ (n+k) ≤ S := hc.le_tsum (n+k) (fun _ _ ↦ by positivity)
  rw [Nat.add_sub_cancel]
  calc
    _ = |c (n+k)| * ρ ^ (n+k) * M / ρ ^ k *
        (((n+k).descFactorial k : ℝ) * (R / ρ) ^ n) := by
      rw [pow_add, div_pow]
      field_simp
    _ ≤ _ := by gcongr

/-- Normal convergence of every derivative series, including the value series. -/
theorem summable_norm_derivatives (hρ : 0 < ρ) (hc : Summable (fun n ↦ |c n| * ρ ^ n))
    (hR : 0 < R) (hRρ : R < ρ) (k : ℕ) (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n : ℕ, ∀ z ∈ closedBall (0 : A) R,
      ‖c n • iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z‖ ≤ b n := by
  refine ⟨_, derivative_majorant hρ hc hR hRρ k
    (show 0 ≤ max 1 ‖(1 : A)‖ from le_max_of_le_left zero_le_one), fun n z hz ↦ ?_⟩
  have he : ‖z‖ ≤ R := by simpa using hz
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_iteratedFDeriv_power_bound n k z).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) he _) (by positivity) (by positivity)

variable [CompleteSpace A]

theorem uniform_derivatives (hρ : 0 < ρ) (hc : Summable (fun n ↦ |c n| * ρ ^ n))
    (hR : 0 < R) (hRρ : R < ρ) (k : ℕ) :
    TendstoUniformlyOn
      (fun N ↦ iteratedFDeriv ℝ k (fun x : A ↦ ∑ n ∈ Finset.range N, c n • x ^ n))
      (fun z ↦ ∑' n, c n • iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z)
      atTop (closedBall 0 R) := by
  obtain ⟨b, hb, h⟩ := summable_norm_derivatives hρ hc hR hRρ k A
  refine (tendstoUniformlyOn_tsum_nat hb h).congr (.of_forall fun N z _ ↦ ?_)
  dsimp only
  rw [iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (f := fun n x ↦ c n • x ^ n)
    (fun n _ ↦ ((contDiff_id.pow n).const_smul _).contDiffAt)]
  apply Finset.sum_congr rfl
  intro i _
  exact (iteratedFDeriv_const_smul_apply (contDiff_id.pow i).contDiffAt).symm

/-- The order-zero statement includes absolute convergence at the
chosen point. `HasSum` for every derivative is an operator-norm assertion. -/
theorem smooth_series (hρ : 0 < ρ) (hc : Summable (fun n ↦ |c n| * ρ ^ n)) :
    let f := fun z : A ↦ ∑' n, c n • z ^ n
    ContDiffOn ℝ ∞ f (ball 0 ρ) ∧
    ∀ z ∈ ball (0 : A) ρ,
      Summable (fun n ↦ ‖c n • z ^ n‖) ∧
      ∀ k : ℕ, HasSum (fun n ↦ c n • iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z)
        (iteratedFDeriv ℝ k f z) := by
  intro f
  let F := fun N (z : A) ↦ ∑ n ∈ Finset.range N, c n • z ^ n
  let G := fun k (z : A) ↦ ∑' n, c n • iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z
  have hs (z) (hz : z ∈ ball (0 : A) ρ) (k : ℕ) :
      Summable (fun n ↦ ‖c n • iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z‖) := by
    obtain ⟨R, hzR, hRρ⟩ := exists_between (mem_ball.mp hz)
    obtain ⟨b, hb, h⟩ := summable_norm_derivatives hρ hc
      (dist_nonneg.trans_lt hzR) hRρ k A
    exact Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _)
      (fun n ↦ h n z (mem_closedBall.mpr hzR.le)) hb
  have hs₀ (z) (hz : z ∈ ball (0 : A) ρ) : Summable (fun n ↦ ‖c n • z ^ n‖) := by
    simpa only [norm_smul, norm_iteratedFDeriv_zero] using hs z hz 0
  have hF (N) : ContDiffOn ℝ ∞ (F N) (ball 0 ρ) :=
    (ContDiff.sum (f := fun n x ↦ c n • x ^ n) (s := Finset.range N)
      (fun n _ ↦ (contDiff_id.pow n).const_smul _)).contDiffOn
  have hf (z) (hz : z ∈ ball (0 : A) ρ) : Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) :=
    (hs₀ z hz).of_norm.hasSum.tendsto_sum_nat
  have hu (k) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (F n)) (G k) atTop (ball 0 ρ) := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z hz
    obtain ⟨R, hzR, hRρ⟩ := exists_between (mem_ball.mp hz)
    exact ⟨closedBall 0 R, mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hzR)) ball_subset_closedBall),
      uniform_derivatives hρ hc (dist_nonneg.trans_lt hzR) hRρ k⟩
  obtain ⟨hd, he⟩ := smooth_limits_of_derivatives isOpen_ball hF hf hu
  refine ⟨hd, fun z hz ↦ ⟨hs₀ z hz, fun k ↦ ?_⟩⟩
  rw [he k hz]
  exact (hs z hz k).of_norm.hasSum

end Curvature.PowerSeries
