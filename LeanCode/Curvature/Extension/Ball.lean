import Curvature.Extension.Ball.Substitution
import Curvature.Extension.Ball.Exterior
import Curvature.Weighted.WeakCalculus.Classical

/-!
# A single ball extension bounded at every integer order

Theorem 24.7 (`sc:extension:all-orders`). The fixed reflection coefficients
and the prescribed cutoff determine the linear operator `extension`.
The bound is uniform over all complete real normed target spaces,
in particular all Euclidean component dimensions, including zero.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : X → E} {δ : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem ae_ball_of_closed (he : EqOn f g (closedBall 0 1)) :
    f =ᵐ[Weighted.vol (Weighted.ball 1)] g := by
  rw [volume_inside]
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact he (ball_subset_closedBall hx)

omit [CompleteSpace E] in
private theorem iterated_memLp (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (i : ℕ) (Ω : Weighted.Region) :
    eLpNorm (iteratedFDeriv ℝ i g) 2 (Weighted.vol Ω) < ⊤ := by
  have hc : Continuous (iteratedFDeriv ℝ i g) :=
    hg.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)
  have hD : MemLp (iteratedFDeriv ℝ i g) 2 volume :=
    hc.memLp_of_hasCompactSupport (hs.iteratedFDeriv i)
  exact (hD.restrict (Ω : Set X)).2

theorem compact_memSobolev (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (Ω : Weighted.Region) (m : ℕ) : Hm Ω m g := by
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hS : Weighted.LocalSobolev Ω m g :=
    Weighted.classical_localSobolev ((hg.of_le hm).contDiffOn)
  refine ⟨hS, Weighted.unweightedNorm_finite_iff.mpr fun α => ?_⟩
  rw [eLpNorm_congr_ae (classical_partial (Ω := Ω) hg.contDiffOn α.val)]
  refine lt_of_le_of_lt ?_ (iterated_memLp hg hs (Weighted.degree α.val) Ω)
  exact eLpNorm_mono_ae (.of_forall fun _ =>
    coordinate_le_iteratedFDeriv α.val hg.contDiffAt)

theorem SmoothData.memSobolev (hf : SmoothData f) (m : ℕ) : Hm (Weighted.ball 1) m f := by
  obtain ⟨g, hg, hs, he⟩ := hf.global
  exact (compact_memSobolev hg hs _ m).congr (ae_ball_of_closed he.symm)

theorem memSobolev_extend (hd : 0 < δ) (hd' : δ < 1 / 4) (hf : SmoothData f) (m : ℕ) :
    Hm ⊤ m (extend δ f) :=
  compact_memSobolev (smooth_extend hd hd' hf) (compact_extend hd f) _ m

theorem norm_split (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    HmNorm ⊤ m g ^ 2 = HmNorm (Weighted.ball 1) m g ^ 2 +
      HmNorm (Weighted.exterior 1) m g ^ 2 := by
  rw [← jetLength_integral _ _ hg, volume_split, lintegral_add_measure,
    jetLength_integral _ _ hg, jetLength_integral _ _ hg]

theorem exterior_norm_sq (hg : ContDiff ℝ ∞ g) (m : ℕ) {N : ℝ≥0∞}
    (h : ∀ i ≤ m, eLpNorm (iteratedFDeriv ℝ i g) 2 (Weighted.vol (Weighted.exterior 1)) ≤ N) :
    HmNorm (Weighted.exterior 1) m g ^ 2 ≤
      (Fintype.card (Weighted.JetIndex m) : ℝ≥0∞) * N ^ 2 := by
  rw [HmNorm, Weighted.unweightedNorm_sq, Weighted.unweightedSq]
  calc
    _ ≤ ∑ _α : Weighted.JetIndex m, N ^ 2 := by
      refine Finset.sum_le_sum fun α _ => ENNReal.pow_le_pow_left ?_
      rw [eLpNorm_congr_ae (classical_partial (Ω := Weighted.exterior 1) hg.contDiffOn α.val)]
      exact (eLpNorm_mono_ae (.of_forall fun _ =>
        coordinate_le_iteratedFDeriv α.val hg.contDiffAt)).trans
          (h _ (Weighted.mem_indices.mp α.property))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The order and width determine the constant before the choice of
target space or input. The operator itself has no order parameter. -/
theorem all_orders (hd : 0 < δ) (hd' : δ < 1 / 4) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f : X → V), SmoothData f →
        HmNorm ⊤ m (extend δ f) ≤ ENNReal.ofReal C * HmNorm (Weighted.ball 1) m f := by
  obtain ⟨D, hD, hD'⟩ := exterior_L2.{u} hd hd' m
  let n := Fintype.card (Weighted.JetIndex m)
  have hc : 1 ≤ 1 + (n : ℝ) * D ^ 2 := le_add_of_nonneg_right (by positivity)
  refine ⟨Real.sqrt (1 + (n : ℝ) * D ^ 2), Real.one_le_sqrt.mpr hc,
    fun {V} _ _ _ f hf => ?_⟩
  obtain ⟨g, hg, _, he⟩ := hf.global
  have hE := smooth_extend hd hd' hf
  have hI : HmNorm (Weighted.ball 1) m (extend δ f) = HmNorm (Weighted.ball 1) m f :=
    ((hf.memSobolev m).1.unweighted_congr (ae_ball_of_closed (extend_agrees δ f).symm)).symm
  have hO : HmNorm (Weighted.exterior 1) m (extend δ f) ^ 2 ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal D * HmNorm (Weighted.ball 1) m f) ^ 2 := by
    refine exterior_norm_sq hE m ?_
    have hfg : HmNorm (Weighted.ball 1) m f = HmNorm (Weighted.ball 1) m g :=
      (hf.memSobolev m).1.unweighted_congr (ae_ball_of_closed he)
    rw [extend_congr hd hd' he, hfg]
    exact hD' g hg
  apply en_le_of_sq_le
  rw [norm_split hE, hI, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (zero_le_one.trans hc), ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hD, add_mul, one_mul, mul_assoc, ← mul_pow]
  exact add_le_add_right hO _

end Curvature.Extension.Ball
