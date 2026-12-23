import Curvature.Elliptic.ReferenceChart.Interpolation
import Curvature.Elliptic.ReferenceChart.Spaces
import Curvature.Harmonic.InteriorHessian.Matrix
import Curvature.Weighted.MetricGradients
import Curvature.Weighted.Products.Pointwise

/-!
# Unweighted bounds from the initial weights

Lemma `st:fd038-2:weighted`. The powers of the weight on the derivatives which occur here are
nonnegative, so the weights can be dropped. The height and the sixth norms come from the weighted
products, and interpolation gives the norms between the second and the sixth.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb.Initial

open Elliptic.ReferenceChart (weighted D interpolate)
open Weighted (weight weight_ge_one weightedNorm MemWeighted pointConstant ordered maxExponent)
open Sobolev (S₃ S₃_pos)

local notation "X" => Weighted.X
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Interpolation between the second and the sixth norm. -/
theorem between_two_six {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    {N : ℝ≥0∞} (hf : AEStronglyMeasurable f volume) (h₂ : eLpNorm f 2 volume ≤ N)
    (h₆ : eLpNorm f 6 volume ≤ N) {p : ℝ≥0∞} (hp : p ∈ Icc (2:ℝ≥0∞) 6) :
    eLpNorm f p volume ≤ N := by
  rcases eq_or_ne N ⊤ with rfl | hN
  · exact le_top
  have m₂ : MemLp f 2 volume := ⟨hf,h₂.trans_lt hN.lt_top⟩
  have m₆ : MemLp f 6 volume := ⟨hf,h₆.trans_lt hN.lt_top⟩
  obtain ⟨m,h⟩ := interpolate hp m₂ m₆
  simp only [Lp.norm_toLp] at h
  refine (ENNReal.toReal_le_toReal m.2.ne hN).mp (h.trans (max_le ?_ ?_))
  · exact ENNReal.toReal_mono hN h₂
  · exact ENNReal.toReal_mono hN h₆

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {h k : X → E}

/-- The comparison of the square-sum norm with the chart sum. -/
def sumCost (s : ℕ) (δ : ℝ) : ℝ := 2 ^ (maxExponent s δ / 2)

theorem sumCost_pos (s : ℕ) (δ : ℝ) : 0 < sumCost s δ := Real.rpow_pos_of_pos two_pos _

omit [FiniteDimensional ℝ E] in
theorem square_le_sum (s : ℕ) (δ : ℝ) (f : X → E) :
    weightedNorm ⊤ s δ f ≤ ENNReal.ofReal (sumCost s δ) * weighted s δ f :=
  (Weighted.cartesian_comparison ⊤ s δ f).2.2.2

omit [FiniteDimensional ℝ E] in
theorem smooth_mem {s : ℕ} {δ : ℝ} (hh : ContDiff ℝ ∞ h) (hf : weighted s δ h < ⊤) :
    MemWeighted ⊤ s δ h := by
  refine ⟨Weighted.classical_localSobolev (hh.contDiffOn.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl s)),
      (square_le_sum s δ h).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩

theorem weight_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : X → F) (x : X)
    {t : ℝ} (ht : 0 ≤ t) : ‖v x‖ ≤ ‖weight x ^ t • v x‖ := by
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (Weighted.weight_pos x).le _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (weight_ge_one x) ht)

/-- The height bound for the continuous representative. -/
theorem height_bound (hm : MemWeighted ⊤ 2 (-1/2) h) (hc : Continuous h) :
    (⨆ x, ‖h x‖ₑ) ≤ pointConstant (-1/2) * weightedNorm ⊤ 2 (-1/2) h := by
  refine iSup_le fun x => le_trans ?_ (hm.pointwise_bound hc x)
  exact enorm_le_iff_norm_le.mpr (weight_mono h x (by norm_num))

theorem metric_bounds (hm : MemWeighted ⊤ 2 (-1/2) h) :
    eLpNorm (D 2 h) 2 volume ≤ ENNReal.ofReal √2 * weightedNorm ⊤ 2 (-1/2) h ∧
    ∀ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (D 1 h) p volume ≤
      ENNReal.ofReal (1 + √2 * S₃) * weightedNorm ⊤ 2 (-1/2) h := by
  have hS := S₃_pos
  constructor
  · refine (eLpNorm_mono fun x => ?_).trans hm.1.metric_second_bound
    have h := weight_mono (ordered ⊤ 2 h) x zero_le_one
    rwa [Real.rpow_one] at h
  · have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1 + √2 * S₃) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
    refine fun p hp => between_two_six ?_ (hm.metric_two.trans (le_mul_of_one_le_left' h₁))
      (hm.metric_six.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left zero_le_one)) _)) hp
    have h := (hm.1.ordered_local (by norm_num : 1 ≤ 2)).aestronglyMeasurable
    rwa [Weighted.vol_top] at h

/-- Each order is bounded by the square-sum norm at first order. -/
theorem order_le (hm : MemWeighted ⊤ 1 (-3/2) k) (j : Fin 2) :
    eLpNorm (ordered ⊤ j.val k) 2 volume ≤ weightedNorm ⊤ 1 (-3/2) k := by
  have h₁ := (Weighted.ordered_weight_comparison hm.1 (-3/2)).2
  rw [Nat.factorial_one,Nat.cast_one,Real.sqrt_one,ENNReal.ofReal_one,one_mul] at h₁
  refine le_trans ?_ h₁
  let T (i : Fin 2) := eLpNorm
    (fun x => weight x ^ ((i.val : ℝ) - -3/2 - 3/2) • ordered ⊤ i.val k x) 2 (Weighted.vol ⊤)
  have h₂ : T j ≤ Weighted.orderedAt weight ⊤ 1 (-3/2) k := by
    have h := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun i => T i ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ j)) (by positivity : (0:ℝ) ≤ 1/2)
    rwa [← ENNReal.rpow_two,one_div,ENNReal.rpow_rpow_inv two_ne_zero,← one_div] at h
  refine le_trans (eLpNorm_mono fun x => weight_mono _ x ?_) ((Weighted.vol_top ▸ le_rfl :
    eLpNorm (fun x => weight x ^ ((j.val : ℝ) - -3/2 - 3/2) • ordered ⊤ j.val k x) 2 volume ≤
      T j).trans h₂)
  have : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  linarith

theorem second_bounds (hm : MemWeighted ⊤ 1 (-3/2) k) :
    eLpNorm (D 1 k) 2 volume ≤ weightedNorm ⊤ 1 (-3/2) k ∧
    ∀ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm k p volume ≤
      ENNReal.ofReal (1 + S₃) * weightedNorm ⊤ 1 (-3/2) k := by
  have hS := S₃_pos
  have h₁ : eLpNorm (D 1 k) 2 volume ≤ weightedNorm ⊤ 1 (-3/2) k := order_le hm 1
  have h₀ : eLpNorm k 2 volume ≤ weightedNorm ⊤ 1 (-3/2) k := by
    refine le_trans (le_of_eq ?_) (order_le hm 0)
    exact (eLpNorm_congr_norm_ae (.of_forall fun x => Weighted.ordered_zero_norm k x)).symm
  have h₆ : eLpNorm k 6 volume ≤ ENNReal.ofReal S₃ * weightedNorm ⊤ 1 (-3/2) k := by
    refine hm.six_zero_one.1.trans (mul_le_mul_right (le_trans (le_of_eq ?_) h₁) _)
    exact eLpNorm_congr_norm_ae (.of_forall fun x => Weighted.gradient_eq_ordered ⊤ k x)
  refine ⟨h₁,fun p hp => between_two_six ?_ ?_ (h₆.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) _)) hp⟩
  · have h := hm.1.localL2.aestronglyMeasurable
    rwa [Weighted.vol_top] at h
  · refine h₀.trans (le_mul_of_one_le_left' ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hS.le)

/-- The absolute constant. It does not depend on the array space. -/
def initialCost : ℝ :=
  1 + ((pointConstant (-1/2)).toReal + √2 + (1 + √2 * S₃)) * sumCost 2 (-1/2) +
    (1 + (1 + S₃)) * sumCost 1 (-3/2)

theorem one_le_initialCost : 1 ≤ initialCost := by
  have hS := S₃_pos
  have h₁ := sumCost_pos 2 (-1/2)
  have h₂ := sumCost_pos 1 (-3/2)
  have h₃ := (pointConstant (-1/2)).toReal_nonneg
  unfold initialCost
  rw [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

/-- The estimate for smooth arrays with values in a finite dimensional real inner product space. -/
theorem initial_bounds (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    (hf : weighted 2 (-1/2) h + weighted 1 (-3/2) k < ⊤) :
    (⨆ x, ‖h x‖ₑ) + eLpNorm (D 2 h) 2 volume + eLpNorm (D 1 k) 2 volume +
        (⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (D 1 h) p volume + eLpNorm k p volume) ≤
      ENNReal.ofReal initialCost * (weighted 2 (-1/2) h + weighted 1 (-3/2) k) := by
  obtain ⟨f₁,f₂⟩ := ENNReal.add_lt_top.mp hf
  have m₁ := smooth_mem hh f₁
  have m₂ := smooth_mem hk f₂
  have hS := S₃_pos
  have a₁ := sumCost_pos 2 (-1/2)
  have a₂ := sumCost_pos 1 (-3/2)
  have c₁ := (pointConstant (-1/2)).toReal_nonneg
  have q₁ := height_bound m₁ hh.continuous
  rw [← ENNReal.ofReal_toReal (Weighted.pointConstant_lt_top (-1/2)).ne] at q₁
  obtain ⟨q₂,q₃⟩ := metric_bounds m₁
  obtain ⟨q₄,q₅⟩ := second_bounds m₂
  set N := weightedNorm ⊤ 2 (-1/2) h
  set L := weightedNorm ⊤ 1 (-3/2) k
  have q₆ : (⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (D 1 h) p volume + eLpNorm k p volume) ≤
      ENNReal.ofReal (1 + √2 * S₃) * N + ENNReal.ofReal (1 + S₃) * L :=
    iSup₂_le fun p hp => add_le_add (q₃ p hp) (q₅ p hp)
  calc _ ≤ ENNReal.ofReal (pointConstant (-1/2)).toReal * N + ENNReal.ofReal √2 * N + L +
        (ENNReal.ofReal (1 + √2 * S₃) * N + ENNReal.ofReal (1 + S₃) * L) :=
        add_le_add (add_le_add (add_le_add q₁ q₂) q₄) q₆
    _ = ENNReal.ofReal ((pointConstant (-1/2)).toReal + √2 + (1 + √2 * S₃)) * N +
        ENNReal.ofReal (1 + (1 + S₃)) * L := by
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ (pointConstant (-1/2)).toReal + √2)
        (by positivity),ENNReal.ofReal_add c₁ (Real.sqrt_nonneg _),
        ENNReal.ofReal_add zero_le_one (by positivity : 0 ≤ 1 + S₃),ENNReal.ofReal_one]
      ring
    _ ≤ ENNReal.ofReal ((pointConstant (-1/2)).toReal + √2 + (1 + √2 * S₃)) *
          (ENNReal.ofReal (sumCost 2 (-1/2)) * weighted 2 (-1/2) h) +
        ENNReal.ofReal (1 + (1 + S₃)) *
          (ENNReal.ofReal (sumCost 1 (-3/2)) * weighted 1 (-3/2) k) :=
      add_le_add (mul_le_mul_right (square_le_sum _ _ _) _)
        (mul_le_mul_right (square_le_sum _ _ _) _)
    _ ≤ ENNReal.ofReal initialCost * weighted 2 (-1/2) h +
        ENNReal.ofReal initialCost * weighted 1 (-3/2) k := by
      rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) <;> unfold initialCost
      · linarith [mul_pos (by positivity : 0 < 1 + (1 + S₃)) a₂]
      · have : 0 ≤ ((pointConstant (-1/2)).toReal + √2 + (1 + √2 * S₃)) * sumCost 2 (-1/2) := by
          positivity
        linarith
    _ = _ := (mul_add _ _ _).symm

end General

/-- **Lemma `st:fd038-2:weighted`.** The 3×3 arrays have the square-sum norm, `D 1` and `D 2` are
the ordered derivative arrays and `weighted` is the chart sum of
Definition `st:fd038-2:conventions`. -/
theorem unweighted_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ h k : X → Mat₃,
    ContDiff ℝ ∞ h → ContDiff ℝ ∞ k → weighted 2 (-1/2) h + weighted 1 (-3/2) k < ⊤ →
    (⨆ x, ‖h x‖ₑ) + eLpNorm (D 2 h) 2 volume + eLpNorm (D 1 k) 2 volume +
        (⨆ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (D 1 h) p volume + eLpNorm k p volume) ≤
      ENNReal.ofReal C * (weighted 2 (-1/2) h + weighted 1 (-3/2) k) := by
  letI : InnerProductSpace ℝ Mat₃ := Harmonic.InteriorHessian.frobeniusInner 3
  exact ⟨initialCost,one_le_initialCost,fun _ _ hh hk hf => initial_bounds hh hk hf⟩

end Curvature.Coulomb.Initial
