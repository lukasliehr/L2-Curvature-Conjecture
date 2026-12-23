import Curvature.Coulomb.InitialFrame.Result

/-!
# Products of small functions with frame coefficients

For Lemma `st:fd038-2:initial-frame`. A smooth function is controlled by the size `η` when its
norms in `Lᵖ(dx)` for `2 ≤ p ≤ 6` and the norm of its gradient in `L²(dx)` are at most `cη`. The
products with bounded factors whose gradients are of size `cη` in `L³(dx)` are again controlled, by
the `(6,3,2)` product bound and `η ≤ 1`. Finite sums and arrays are controlled as well.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.InitialFrame

open Harmonic (X)
open Sobolev (axis classicalGradient S₃)
open Canonical (gradient_smooth lowCost lowCost_pos component_le)

section General

variable {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U] {η : ℝ≥0∞} {c d : ℝ}

/-- The norms `‖q‖_p` for `2 ≤ p ≤ 6` and `‖Dq‖₂` of a smooth function are at most `cη`. -/
structure Controlled (η : ℝ≥0∞) (c : ℝ) (q : X → V) : Prop where
  smooth : ContDiff ℝ ∞ q
  values : ∀ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm q p volume ≤ ENNReal.ofReal c * η
  gradient : eLpNorm (classicalGradient q) 2 volume ≤ ENNReal.ofReal c * η

/-- A smooth factor with supremum at most `c` and `‖Df‖₃ ≤ cη`. -/
structure Factor (η : ℝ≥0∞) (c : ℝ) (f : X → V) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounded : ∀ x, ‖f x‖ ≤ c
  gradient : eLpNorm (classicalGradient f) 3 volume ≤ ENNReal.ofReal c * η

/-- A linear contraction of the values does not increase the gradient. -/
theorem gradient_linear_le (L : V →L[ℝ] W) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) {f : X → V}
    (hf : ContDiff ℝ ∞ f) (x : X) :
    ‖classicalGradient (fun y => L (f y)) x‖ ≤ ‖classicalGradient f x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  have h := (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg norm (DFunLike.congr_fun h (axis i))).trans_le (hL _)

theorem Factor.linear {f : X → V} (h : Factor η c f) (L : V →L[ℝ] W) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    Factor η c fun x => L (f x) where
  smooth := L.contDiff.comp h.smooth
  bounded x := (hL _).trans (h.bounded x)
  gradient := (eLpNorm_mono (gradient_linear_le L hL h.smooth)).trans h.gradient

theorem Controlled.linear {q : X → V} (h : Controlled η c q) (L : V →L[ℝ] W)
    (hL : ∀ v, ‖L v‖ ≤ ‖v‖) : Controlled η c fun x => L (q x) where
  smooth := L.contDiff.comp h.smooth
  values p hp := (eLpNorm_mono fun x => hL (q x)).trans (h.values p hp)
  gradient := (eLpNorm_mono (gradient_linear_le L hL h.smooth)).trans h.gradient

theorem Controlled.mono {q : X → V} (h : Controlled η c q) (hc : c ≤ d) : Controlled η d q where
  smooth := h.smooth
  values p hp := (h.values p hp).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)
  gradient := h.gradient.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)

theorem Controlled.congr {q q' : X → V} (h : Controlled η c q) (he : ∀ x, q' x = q x) :
    Controlled η c q' := (funext he : q' = q) ▸ h

theorem Controlled.add {q q' : X → V} (h : Controlled η c q) (h' : Controlled η d q')
    (hc : 0 ≤ c) (hd : 0 ≤ d) : Controlled η (c + d) fun x => q x + q' x where
  smooth := h.smooth.add h'.smooth
  values p hp := by
    rw [ENNReal.ofReal_add hc hd, add_mul]
    exact (eLpNorm_add_le h.smooth.continuous.aestronglyMeasurable
      h'.smooth.continuous.aestronglyMeasurable (one_le_two.trans hp.1)).trans
        (add_le_add (h.values p hp) (h'.values p hp))
  gradient := by
    have he : classicalGradient (fun x => q x + q' x) =
        classicalGradient q + classicalGradient q' := by
      funext x
      refine PiLp.ext fun i => ?_
      exact DFunLike.congr_fun (fderiv_fun_add (h.smooth.differentiable (by simp) x)
        (h'.smooth.differentiable (by simp) x)) (axis i)
    rw [he, ENNReal.ofReal_add hc hd, add_mul]
    exact (eLpNorm_add_le (gradient_smooth h.smooth).continuous.aestronglyMeasurable
      (gradient_smooth h'.smooth).continuous.aestronglyMeasurable one_le_two).trans
        (add_le_add h.gradient h'.gradient)

theorem controlled_zero : Controlled η c fun _ : X => (0 : V) where
  smooth := contDiff_const
  values p _ := by
    rw [eLpNorm_zero']
    exact zero_le
  gradient := by
    have he : classicalGradient (fun _ : X => (0 : V)) = 0 := by
      funext x
      refine PiLp.ext fun i => ?_
      change fderiv ℝ (fun _ : X => (0 : V)) x (axis i) = 0
      rw [fderiv_fun_const]
      rfl
    rw [he, eLpNorm_zero]
    exact zero_le

theorem Controlled.sum {ι : Type*} (s : Finset ι) {q : ι → X → V} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, Controlled η c (q i)) :
    Controlled η (s.card * c) fun x => ∑ i ∈ s, q i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact controlled_zero
  | insert i s hi ih =>
    have h₁ := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hc (by positivity)
    refine (h₁.mono (le_of_eq ?_)).congr fun x => Finset.sum_insert hi
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    ring

/-- The product of a factor and a controlled function. -/
theorem Factor.bilinear (T : V →L[ℝ] W →L[ℝ] U) (hT : ∀ v w, ‖T v w‖ ≤ ‖v‖ * ‖w‖) {f : X → V}
    {q : X → W} (h : Factor η c f) (h' : Controlled η d q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hη : η ≤ 1) : Controlled η (6 * (c * d)) fun x => T (f x) (q x) := by
  have m₁ : AEStronglyMeasurable (fun x => ‖classicalGradient f x‖) volume :=
    (gradient_smooth h.smooth).continuous.norm.aestronglyMeasurable
  have m₂ : AEStronglyMeasurable (fun x => ‖q x‖) volume :=
    h'.smooth.continuous.norm.aestronglyMeasurable
  have m₃ : AEStronglyMeasurable (fun x => ‖classicalGradient q x‖) volume :=
    (gradient_smooth h'.smooth).continuous.norm.aestronglyMeasurable
  have hcd := mul_nonneg hc hd
  refine ⟨T.isBoundedBilinearMap.contDiff.comp (h.smooth.prodMk h'.smooth), fun p hp => ?_, ?_⟩
  · have h₁ (x : X) : ‖T (f x) (q x)‖ ≤ c * ‖q x‖ :=
      (hT _ _).trans (mul_le_mul_of_nonneg_right (h.bounded x) (norm_nonneg _))
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall h₁) p).trans ?_
    refine (mul_le_mul_right (h'.values p hp) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · have h₁ (x : X) : ‖classicalGradient (fun y => T (f y) (q y)) x‖ ≤
        3 * (‖classicalGradient f x‖ * ‖q x‖) + 3 * c * ‖classicalGradient q x‖ := by
      refine (gradient_bilinear_le T hT h.smooth h'.smooth x).trans ?_
      rw [mul_add, mul_assoc 3 c]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (h.bounded x) (norm_nonneg _)) (by norm_num))
    have h₂ : eLpNorm (fun x => ‖classicalGradient f x‖ * ‖q x‖) 2 volume ≤
        ENNReal.ofReal (c * d) * η := by
      refine (holder_three_six m₁ m₂).trans ?_
      rw [eLpNorm_norm, eLpNorm_norm, ENNReal.ofReal_mul hc, mul_assoc]
      exact mul_le_mul' (h.gradient.trans ((mul_le_mul_right hη _).trans_eq (mul_one _)))
        (h'.values 6 ⟨by norm_num, le_rfl⟩)
    refine (two_terms (by norm_num) (by positivity) (m₁.mul m₂) m₃ one_le_two h₁).trans
      ((collect (by norm_num) hcd (by positivity) hd h₂ (by
        rw [eLpNorm_norm]; exact h'.gradient)).trans_eq ?_)
    congr 2
    ring

theorem Factor.mul {f q : X → ℝ} (h : Factor η c f) (h' : Controlled η d q) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hη : η ≤ 1) : Controlled η (6 * (c * d)) fun x => f x * q x :=
  Factor.bilinear (ContinuousLinearMap.mul ℝ ℝ) (fun v w => (norm_mul v w).le) h h' hc hd hη

/-- An array of controlled real functions. -/
theorem controlled_array {κ : Type*} [Fintype κ] [DecidableEq κ] (hc : 0 ≤ c)
    {q : X → EuclideanSpace ℝ κ} (h : ∀ i, Controlled η c fun x => q x i) :
    Controlled η (Fintype.card κ * c) q := by
  let L (i : κ) : ℝ →L[ℝ] EuclideanSpace ℝ κ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (PiLp.single 2 i (1:ℝ) : EuclideanSpace ℝ κ)
  have hL (i : κ) (v : ℝ) : ‖L i v‖ ≤ ‖v‖ := by
    refine (norm_smul v (PiLp.single 2 i (1:ℝ) : EuclideanSpace ℝ κ)).trans_le ?_
    rw [PiLp.norm_single, norm_one, mul_one]
  have h₁ := Controlled.sum Finset.univ hc fun i _ => (h i).linear (L i) (hL i)
  rw [Finset.card_univ] at h₁
  refine h₁.congr fun x => PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine ((Finset.sum_eq_single j (fun i _ hi => ?_) fun h =>
    absurd (Finset.mem_univ j) h).trans ?_).symm
  · change q x i • (PiLp.single 2 i (1:ℝ) : EuclideanSpace ℝ κ) j = 0
    rw [PiLp.single_apply, if_neg hi.symm, smul_zero]
  · change q x j • (PiLp.single 2 j (1:ℝ) : EuclideanSpace ℝ κ) j = q x j
    rw [PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one]

/-- The norms from `‖q‖₂` and `‖Dq‖₂` by the Sobolev inequality. -/
theorem controlled_of_two [FiniteDimensional ℝ V] {q : X → V} (hq : ContDiff ℝ ∞ q) (hη : η < ⊤)
    (h₀ : eLpNorm q 2 volume ≤ η) (h₁ : eLpNorm (classicalGradient q) 2 volume ≤ η) :
    Controlled η lowCost q := by
  have hD := gradient_smooth hq
  have hw : Sobolev.HasWeakGradient ⊤ q (classicalGradient q) :=
    ⟨hq.continuous.locallyIntegrable.locallyIntegrableOn _, fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn (hq.of_le (by simp)).contDiffOn _⟩
  have h₆ := (Sobolev.Approximation.sobolev_two
    ⟨hq.continuous.aestronglyMeasurable, h₀.trans_lt hη⟩ hw
      ⟨hD.continuous.aestronglyMeasurable, h₁.trans_lt hη⟩).2
  have hc : ENNReal.ofReal lowCost = 1 + ENNReal.ofReal S₃ := by
    rw [lowCost, ENNReal.ofReal_add zero_le_one Sobolev.S₃_pos.le, ENNReal.ofReal_one]
  refine ⟨hq, fun p hp => ?_, ?_⟩
  · refine Initial.between_two_six hq.continuous.aestronglyMeasurable ?_ ?_ hp
    · rw [hc, add_mul, one_mul]
      exact h₀.trans (le_add_right le_rfl)
    · rw [hc, add_mul, one_mul]
      exact h₆.trans ((mul_le_mul_right h₁ _).trans (le_add_left le_rfl))
  · rw [hc, add_mul, one_mul]
    exact h₁.trans (le_add_right le_rfl)

end General

/-! ### The conventions for the norm of `H¹(dx)` -/

/-- The norm of `H¹(dx)` as the sum over the multi-indices of order at most one. -/
def indexNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q : X → V) : ℝ≥0∞ :=
  eLpNorm q 2 volume + ∑ i, eLpNorm (fun x => fderiv ℝ q x (axis i)) 2 volume

theorem Controlled.normOne_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {η : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) {q : X → V} (h : Controlled η c q) :
    normOne q ≤ ENNReal.ofReal (2 * c) * η := by
  rw [normOne, Canonical.order_one, two_mul, ENNReal.ofReal_add hc hc, add_mul]
  exact add_le_add (h.values 2 ⟨le_rfl, by norm_num⟩) h.gradient

theorem Controlled.indexNorm_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {η : ℝ≥0∞} {c : ℝ} {q : X → V} (h : Controlled η c q) :
    indexNorm q ≤ ENNReal.ofReal (4 * c) * η := by
  have h₁ (i : Fin 3) : eLpNorm (fun x => fderiv ℝ q x (axis i)) 2 volume ≤
      ENNReal.ofReal c * η :=
    (eLpNorm_mono fun x => component_le q x i).trans h.gradient
  refine (add_le_add (h.values 2 ⟨le_rfl, by norm_num⟩)
    (Finset.sum_le_sum fun i _ => h₁ i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  push_cast
  ring

end Curvature.Coulomb.InitialFrame
