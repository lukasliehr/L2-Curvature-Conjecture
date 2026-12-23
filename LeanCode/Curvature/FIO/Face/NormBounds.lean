import Curvature.FIO.Face.Norms

/-!
# Measurable functions with bounded norms

For `st:p1-source:derivative`. A bound consists of the measurability of a real function, a bound of
its norm and the sign of the bound. Bounds are stable under sums, multiples, Hölder products and
pointwise domination. A function bounded pointwise and in `L²` by the same number has this bound in
every `Lⁿ`, `n ≥ 2`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace Curvature.FIO.Face

theorem holder_six : ENNReal.HolderTriple 6 6 3 :=
  ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩

theorem holder_mixed : ENNReal.HolderTriple 6 2 (3/2) :=
  ENNReal.HolderTriple.of_toReal ⟨by norm_num [ENNReal.toReal_div],by norm_num,by norm_num⟩

variable {α : Type*} [MeasurableSpace α]

/-- A measurable real function with norm at most `c` in `L^q(μ)`. -/
structure NormBound (μ : Measure α) (q : ℝ≥0∞) (f : α → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  strong : AEStronglyMeasurable f μ
  le : eLpNorm f q μ ≤ ENNReal.ofReal c

namespace NormBound
variable {μ : Measure α} {f g : α → ℝ} {c d : ℝ} {q : ℝ≥0∞}

theorem add (h : NormBound μ q f c) (h' : NormBound μ q g d) (hq : 1 ≤ q) :
    NormBound μ q (fun x => f x + g x) (c + d) :=
  ⟨add_nonneg h.nonneg h'.nonneg,h.strong.add h'.strong,
    bound_add hq h.strong h'.strong h.nonneg h'.nonneg h.le h'.le⟩

theorem scale (h : NormBound μ q f c) {a : ℝ} (ha : 0 ≤ a) :
    NormBound μ q (fun x => a * f x) (a * c) :=
  ⟨mul_nonneg ha h.nonneg,h.strong.const_mul a,bound_scale ha h.le⟩

/-- Hölder's inequality. -/
theorem mul {r s : ℝ≥0∞} [ENNReal.HolderTriple r q s] (h : NormBound μ r f c)
    (h' : NormBound μ q g d) : NormBound μ s (fun x => f x * g x) (c * d) :=
  ⟨mul_nonneg h.nonneg h'.nonneg,h.strong.mul h'.strong,
    bound_product h.strong h'.strong h.nonneg h.le h'.le⟩

theorem weaken (h : NormBound μ q f c) (hc : c ≤ d) : NormBound μ q f d :=
  ⟨h.nonneg.trans hc,h.strong,h.le.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem dom (h : NormBound μ q g c) (hf : AEStronglyMeasurable f μ)
    (hfg : ∀ᵐ x ∂μ, |f x| ≤ g x) : NormBound μ q f c :=
  ⟨h.nonneg,hf,(eLpNorm_mono_ae_real hfg).trans h.le⟩

/-- A finite sum of bounded functions. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ} (hq : 1 ≤ q)
    (h : ∀ i ∈ s, NormBound μ q (f i) (c i)) :
    NormBound μ q (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨le_rfl,aestronglyMeasurable_const,by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hq

/-- A pointwise bound and the bound in `L²` give the bound in `Lⁿ` for `n ≥ 2`. -/
theorem power (h : NormBound μ 2 f c) (hf : ∀ᵐ x ∂μ, |f x| ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    NormBound μ n f c := by
  refine ⟨h.nonneg,h.strong,?_⟩
  have hp {k : ℕ} (hk : 0 < k) : eLpNorm f k μ ^ k = ∫⁻ x, ‖f x‖ₑ ^ k ∂μ := by
    simpa only [NNReal.coe_natCast,ENNReal.coe_natCast,ENNReal.rpow_natCast] using
      eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (k : ℝ≥0)) (by positivity)
  have hs : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal c := hf.mono fun x hx => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx
  apply (ENNReal.pow_le_pow_left_iff (show n ≠ 0 by omega)).mp
  rw [hp (by omega)]
  have he : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by simpa using hp (show 0 < 2 by decide)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal c ^ (n-2) * ‖f x‖ₑ ^ 2 ∂μ := by
      refine lintegral_mono_ae (hs.mono fun x hx => ?_)
      exact le_trans (le_of_eq (by rw [← pow_add,Nat.sub_add_cancel hn]))
        (mul_le_mul_left (ENNReal.pow_le_pow_left (n := n-2) hx) (‖f x‖ₑ ^ 2))
    _ = ENNReal.ofReal c ^ (n-2) * eLpNorm f 2 μ ^ 2 := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),he]
    _ ≤ ENNReal.ofReal c ^ n := (mul_le_mul_right (ENNReal.pow_le_pow_left h.le) _).trans_eq
      (by rw [← pow_add,Nat.sub_add_cancel hn])

/-- The indicator of a set of finite measure. -/
theorem indicator_one {s : Set α} (hs : MeasurableSet s) {a : ℝ} (ha : 1 ≤ a)
    (h : μ s ≤ ENNReal.ofReal a) (hq : 1 ≤ q) :
    NormBound μ q (s.indicator fun _ => (1:ℝ)) a := by
  refine ⟨zero_le_one.trans ha,(stronglyMeasurable_const.indicator hs).aestronglyMeasurable,?_⟩
  refine (eLpNorm_indicator_const_le (1:ℝ) q).trans ?_
  rw [enorm_one,one_mul]
  have h₁ : 1 / q.toReal ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rcases eq_or_ne q ⊤ with rfl | ht
    · simp
    · have : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono ht hq
      exact (div_le_one (by linarith)).mpr this
  refine (ENNReal.rpow_le_rpow h h₁.1).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ h₁.2).trans_eq (ENNReal.rpow_one _)
  exact ENNReal.one_le_ofReal.mpr ha

end NormBound
end Curvature.FIO.Face
