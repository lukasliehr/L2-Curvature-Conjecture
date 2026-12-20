import Curvature.Harmonic.Endpoint
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Local interpolation from a prescribed weak Hessian

`sc:harmonic:chart-compactness`. Compact containment establishes local
membership first. Only the interpolation inequality and the given
L-infinity and Hessian sizes enter the quantitative estimate.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Harmonic

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region size Q M₀ A)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Domain 3 → E} {G : Domain 3 → Gradient 3 E}
    {T : Domain 3 → Hessian 3 E} {r R : ℝ} {c : Domain 3}

def volumeFactor (r : ℝ) :=
  ((volume (ball (0 : Domain 3) r)) ^ (1 / (2:ℝ))).toReal

def localConstant (r : ℝ) := 1 + Real.sqrt 3 * (M₀ * A r * volumeFactor r + Real.sqrt 2)

theorem volumeFactor_nonneg (r : ℝ) : 0 ≤ volumeFactor r := ENNReal.toReal_nonneg

theorem localConstant_pos (hr : 0 < r) : 0 < localConstant r := by
  have := Sobolev.Ball.M₀_pos
  have := Sobolev.Ball.A_pos hr
  have := volumeFactor_nonneg r
  unfold localConstant
  positivity

theorem ordered_local (hrR : r < R) (hf : ContDiffOn ℝ ∞ f (ball c R))
    (ht : MemLp T 2 (volume.restrict (ball c R)))
    (hw : Elliptic.WeakHessian (region c R) f T) :
    OrderedData (region c r) 2 2 f (D₁ f) T := by
  have hsub := closedBall_subset_ball (x := c) hrR
  have hk := isCompact_closedBall c r
  have hu : region c r ≤ region c R := ball_subset_ball hrR.le
  have hm := Measure.restrict_mono_set (volume : Measure (Domain 3))
    (ball_subset_closedBall (x := c) (ε := r))
  have hg : ContinuousOn (D₁ f) (ball c R) :=
    fun x hx => (continuousAt_D₁ (hf.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have hg' := (memLp_two_of_continuousOn (μ := volume) hg hsub hk).mono_measure hm
  have hf' := (memLp_two_of_continuousOn (μ := volume) hf.continuousOn hsub hk).mono_measure hm
  exact ⟨hf',hg',ht.mono_measure (Measure.restrict_mono_set _ hu),
    fun _ => ⟨(hf.continuousOn.mono hu).locallyIntegrableOn isOpen_ball.measurableSet,
      fun i => hasWeakDeriv_of_contDiffOn ((hf.mono hu).of_le (by simp)) (axis i)⟩,
    fun _ i j => (hw i j).restrict hu⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem finite_domain_bound (hrR : r < R) (hf : MemLp f ⊤ (volume.restrict (ball c R))) :
    size (region c r) f ≤ volumeFactor r * (eLpNorm f ⊤ (volume.restrict (ball c R))).toReal := by
  have hμ := Measure.restrict_mono_set (volume : Measure (Domain 3)) (ball_subset_ball (x := c) hrR.le)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_top : (2:ℝ≥0∞) ≤ ⊤)
    (hf.1.mono_measure hμ)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_top, div_zero, sub_zero, ENNReal.toReal_ofNat] at he
  have hm := he.trans (mul_le_mul_left (eLpNorm_mono_measure f hμ) _)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) measure_ball_lt_top.ne).ne) hm
  rw [ENNReal.toReal_mul, mul_comm, EuclideanSpace.volume_ball_fin_three] at ht
  rw [volumeFactor, EuclideanSpace.volume_ball_fin_three]
  exact ht

private theorem interpolation_arithmetic {K L J a b : ℝ}
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hj : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : b ^ 2 = a ^ 2 + J ^ 2)
    (hi : a ≤ Real.sqrt K * Real.sqrt L * Real.sqrt b) :
    b ≤ K * L + Real.sqrt 2 * J := by
  have ht := pow_le_pow_left₀ ha hi 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hk, Real.sq_sqrt hl, Real.sq_sqrt hb] at ht
  have h₁ : b ^ 2 ≤ (K * L) ^ 2 + 2 * J ^ 2 := by nlinarith [sq_nonneg (b - K * L)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq, mul_pow (Real.sqrt _), Real.sq_sqrt (by norm_num)]
  exact h₁.trans (by linarith [show 0 ≤ 2 * (K * L) * (Real.sqrt 2 * J) by positivity])

theorem estimate_two (hr : 0 < r) (h : OrderedData (region c r) 2 2 f G T) :
    Q (region c r) 2 f G T ≤ M₀ * A r * size (region c r) f + Real.sqrt 2 * size (region c r) T := by
  refine interpolation_arithmetic (mul_pos Sobolev.Ball.M₀_pos (Sobolev.Ball.A_pos hr)).le
    (Sobolev.Ball.size_nonneg _ _) (Sobolev.Ball.size_nonneg _ _)
    (Sobolev.Ball.Q_nonneg _ _ _ _ _) (Sobolev.Ball.Q_nonneg _ _ _ _ _) ?_
    (Sobolev.Ball.interpolation hr h)
  simp only [Q, if_pos (by decide : 1 ≤ 2), if_pos le_rfl, if_neg (by decide : ¬2 ≤ 1), add_zero]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

theorem local_interpolation (hr : 0 < r) (hrR : r < R) (hf : ContDiffOn ℝ ∞ f (ball c R))
    (hf' : MemLp f ⊤ (volume.restrict (ball c R)))
    (ht : MemLp T 2 (volume.restrict (ball c R)))
    (hw : Elliptic.WeakHessian (region c R) f T) :
    OrderedData (region c r) 2 2 f (D₁ f) T ∧
      (orderedSize (region c r) 2 2 f (D₁ f) T).toReal ≤ localConstant r *
        ((eLpNorm f ⊤ (volume.restrict (ball c R))).toReal + size (region c R) T) := by
  have hd := ordered_local hrR hf ht hw
  refine ⟨hd,(Sobolev.Ball.sum_le_Q_two hd).trans
    ((mul_le_mul_of_nonneg_left (estimate_two hr hd) (Real.sqrt_nonneg _)).trans ?_)⟩
  have hk := mul_pos Sobolev.Ball.M₀_pos (Sobolev.Ball.A_pos hr)
  have he : size (region c r) T ≤ size (region c R) T :=
    ENNReal.toReal_mono ht.2.ne (eLpNorm_mono_measure T
      (Measure.restrict_mono_set _ (ball_subset_ball hrR.le)))
  have hb := add_le_add (mul_le_mul_of_nonneg_left (finite_domain_bound hrR hf') hk.le)
    (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2))
  refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans ?_
  have h₀ := volumeFactor_nonneg r
  have h₁ := Sobolev.Ball.size_nonneg (region c R) T
  have h₂ : 0 ≤ M₀ * A r * volumeFactor r := mul_nonneg hk.le h₀
  let L := (eLpNorm f ⊤ (volume.restrict (ball c R))).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hz : 0 ≤ L + size (region c R) T := add_nonneg hL h₁
  rw [localConstant, add_mul, one_mul, mul_assoc (Real.sqrt 3)]
  refine le_add_of_nonneg_of_le hz (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [add_mul, ← mul_assoc (M₀ * A r)]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₁) h₂)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL) (Real.sqrt_nonneg _))

theorem local_continuity (hr : 0 < r) (hrR : r < R) (h : OrderedData (region c R) 2 2 f G T) :
    ∃ v : Domain 3 → E, ContinuousOn v (ball c r) ∧ v =ᵐ[volume.restrict (ball c r)] f ∧
      (∀ w, ContinuousOn w (ball c r) → w =ᵐ[volume.restrict (ball c r)] f →
        EqOn w v (ball c r)) ∧
      eLpNorm f ⊤ (volume.restrict (ball c r)) + eLpNorm G 6 (volume.restrict (ball c r)) +
        Morrey.seminorm (ball c r) (1/2) v ≤
          ENNReal.ofReal (endpointConstant R) * orderedSize (region c R) 2 2 f G T := by
  obtain ⟨v,hv,he,hu,_,hb⟩ := endpoint hr hrR h
  refine ⟨v,hv,he,hu,(add_le_add_left (add_le_add_left ?_ _) _).trans hb⟩
  rw [← eLpNorm_congr_ae he, eLpNorm_exponent_top, eLpNormEssSup]
  exact essSup_le_of_ae_le _ (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact le_iSup₂_of_le x hx le_rfl)

end Curvature.Harmonic
