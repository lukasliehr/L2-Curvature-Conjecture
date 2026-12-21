import Curvature.Introduction.Size
import Curvature.Harmonic.Exterior
import Curvature.Harmonic.TensorComparison
import Curvature.Green.Comparison.Norm

/-!
# Intrinsic control of coordinate sources on the exterior

Step 1 of `st:a3-harmonic-order:coordinates`. Inverse-metric
comparison pays a half power of Λ for each covariant slot.
The L² change of measure contributes another three quarters.
Use the sum of the intrinsic lengths to dominate all the entries
of both arrays at the same order.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Orders

open Weighted (exterior vol)
local notation "I" => 𝓘(ℝ,X)

section Pointwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {r Λ : ℝ} (c : ExteriorChart hg r Λ)

theorem ricci_derivatives (hg : IsRiemannian I g) (j : ℕ) :
    derivatives hg (ricci hg) j = hg.ricciJetTensor j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [derivatives,ih,hg.ricciJetTensor_succ basis]

theorem second_derivatives {k : BilinearField I M}
    (hk : Coarea.RegularTensor I Initial.basis ∞ (Tensor.ofFormField k)) (j : ℕ) :
    derivatives hg (Tensor.ofFormField k) j = hg.covJets hk j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [derivatives,ih,hg.covJets_succ]

theorem entry_bound {d q : ℕ} (h : d ≤ q + 2) (F : Tensor.Field X M 0 d)
    {x : X} (hx : x ∈ c.y.target) (i : Fin d → Fin 3) :
    |Tensor.inChart basis c.y F Fin.elim0 i x| ≤
      Λ ^ (((q:ℝ)+2)/2) * hg.tensorNorm (F (c.y.symm x)) := by
  obtain ⟨p,hp,rfl⟩ := c.y.surjOn hx
  let A : EuclideanSpace ℝ (Tensor.Index (Fin 3) 0 d) :=
    WithLp.toLp 2 (Tensor.components (Atlas.coordinateBasis c.chart hp basis) 0 d (F p))
  have hb : Λ ^ (-((d:ℝ) / 2)) * ‖A‖ ≤ hg.tensorNorm (F p) :=
    (tensor_comparison hg c.chart c.one c.elliptic hp (F p)).1
  have hΛ := zero_lt_one.trans_le c.one
  rw [Real.rpow_neg hΛ.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hΛ _)] at hb
  have hn : 0 ≤ hg.tensorNorm (F p) := Real.sqrt_nonneg _
  rw [c.y.left_inv hp,Tensor.inChart_apply basis c.chart hp,← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le A (Fin.elim0,i)).trans (hb.trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le c.one
      (by have he : (d:ℝ) ≤ q + (2:ℝ) := by exact_mod_cast h
          linarith)) hn))

theorem chart_size [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {t : ℝ} (ht : r < t) (u : M → ℝ) :
    eLpNorm (u ∘ c.y.symm) 2 (vol (exterior t)) ≤
      ENNReal.ofReal (Λ ^ (3/4:ℝ)) * eLpNorm u 2 (volumeMeasure hg) := by
  have h : Green.Comparison g c.y c.y.source Λ :=
    ⟨Subset.rfl,c.one,fun y hy => c.elliptic y (c.y.image_source_eq_target ▸ hy)⟩
  have hb := (h.scalar hg c.chart c.y.open_source.measurableSet.nullMeasurableSet u 2).2
  rw [c.y.image_source_eq_target,show 3 / (2 * (2:ℝ≥0∞).toReal) = 3/4 by norm_num] at hb
  have hs : (exterior t : Set X) ⊆ c.y.target := fun _ hx => c.mem_target.mpr (ht.trans hx)
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)).trans
    (hb.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _))

end Pointwise

theorem intrinsic_bound (D : MaximalData) {r Λ : ℝ} (c : ExteriorChart D.metric r Λ)
    {q n : ℕ} (hn : 2 ≤ n) (hnq : n ≤ q) {t : ℝ} (ht : r < t) (hP : D.P (q-1) < ⊤) :
    ∃ v : X → ℝ, MemLp v 2 (vol (exterior t)) ∧
      eLpNorm v 2 (vol (exterior t)) ≤
        ENNReal.ofReal (2 * Λ ^ (((q:ℝ)+2)/2 + 3/4) * (D.P (q-1)).toReal) ∧
      (∀ x ∈ exterior t, ∀ i, |(-2:ℝ) * c.V (ricci D.metric) (n-1) i x| ≤ |v x|) ∧
      (∀ x ∈ exterior t, ∀ i, |c.V (Tensor.ofFormField D.k) n i x| ≤ |v x|) := by
  cases n with
  | zero => omega
  | succ j =>
    have hj : j ≤ q-1 := by omega
    let F := D.metric.ricciJetTensor j
    let K := D.metric.covJets D.k_regular.coarea (j+1)
    let f := fun p => D.metric.tensorNorm (F p)
    let k := fun p => D.metric.tensorNorm (K p)
    let a := Λ ^ (((q:ℝ)+2)/2)
    let v := (2*a) • ((f+k) ∘ c.y.symm)
    have hΛ := zero_lt_one.trans_le c.one
    have ha : 0 < a := Real.rpow_pos_of_pos hΛ _
    have hs : (exterior t : Set X) ⊆ c.y.target := fun _ hx => c.mem_target.mpr (ht.trans hx)
    have hf : Continuous f := D.metric.continuous_tensorNorm_regular
      (D.metric.regular_ricciJetTensor (chartExtensions_of_smooth contMDiff_id) Initial.basis j)
    have hk : Continuous k := D.metric.continuous_tensorNorm_regular
      (D.metric.covJets_regular D.k_regular.coarea (j+1))
    have hc : ContinuousOn v (exterior t) :=
      continuousOn_const.smul ((hf.add hk).comp_continuousOn (c.y.symm.continuousOn.mono hs))
    have hb : eLpNorm v 2 (vol (exterior t)) ≤
        ENNReal.ofReal (2 * Λ ^ (((q:ℝ)+2)/2 + 3/4) * (D.P (q-1)).toReal) := by
      obtain ⟨h₁,h₂⟩ := D.metric.intrinsic_memLp D.k_regular.coarea hj hP
      have hh : eLpNorm (f+k) 2 (volumeMeasure D.metric) ≤ D.P (q-1) :=
        (eLpNorm_add_le h₁.1 h₂.1 (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans
          (D.metric.intrinsicTerm_le D.k_regular.coarea hj)
      rw [show v = _ from rfl,eLpNorm_const_smul,← ofReal_norm,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2*a)]
      refine (mul_le_mul_right ((chart_size c ht (f+k)).trans (mul_le_mul_right hh _)) _).trans_eq ?_
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),Real.rpow_add hΛ,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (Λ ^ (((q:ℝ)+2)/2) * Λ ^ (3/4:ℝ))),
        ENNReal.ofReal_toReal hP.ne,mul_assoc]
    have hv (x) : v x = 2*a*(f (c.y.symm x) + k (c.y.symm x)) := rfl
    have hfn (p) : 0 ≤ f p := Real.sqrt_nonneg _
    have hkn (p) : 0 ≤ k p := Real.sqrt_nonneg _
    refine ⟨v,⟨hc.aestronglyMeasurable (exterior t).isOpen.measurableSet,
      hb.trans_lt ENNReal.ofReal_lt_top⟩,hb,?_,?_⟩
    · intro x hx i
      have he := entry_bound c (q := q) (by omega : 2+j ≤ q+2) F (hs hx) i
      change |Tensor.inChart basis c.y F Fin.elim0 i x| ≤ a * f (c.y.symm x) at he
      rw [V,ricci_derivatives,hv,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hkn _)) (by positivity)).trans
        (le_abs_self _)
    · intro x hx i
      have he := entry_bound c (q := q) (by omega : 2+(j+1) ≤ q+2) K (hs hx) i
      change |Tensor.inChart basis c.y K Fin.elim0 i x| ≤ a * k (c.y.symm x) at he
      rw [V,second_derivatives D.k_regular.coarea,hv]
      refine he.trans (le_trans ?_ (le_abs_self _))
      exact mul_le_mul (by linarith) (le_add_of_nonneg_left (hfn _)) (hkn _) (by positivity)

end Curvature.Harmonic.ExteriorChart.Orders
