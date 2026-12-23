import Curvature.ProductSlab.TemporalTerms

/-!
# First-order temporal and quadratic contractions

Lemma `st:fd156-1:other-commutator`. On each slice `Ta` is bounded in the second norm by the
acceleration identity and in the norm with exponent `42/13` by `TA₀`, so interpolation gives its
third norm. The rotation term pairs `TA₀` with the norm of `dφ` with exponent `21/4`, and the
quadratic coefficient is the square of `|A| + |A₀|`. Hölder on the slices gives the volume norms.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- An intermediate norm is at most the maximum of the two outer ones. -/
theorem interpolation_max {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {p p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hf : Measurable fun x => ‖f x‖) (hθ : θ ∈ Icc (0:ℝ) 1)
    (he : ENNReal.ofReal (1-θ) / p₀ + ENNReal.ofReal θ / p₁ = p⁻¹) :
    eLpNorm f p μ ≤ max (eLpNorm f p₀ μ) (eLpNorm f p₁ μ) := by
  refine (Sequence.interpolation hf hθ he).trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow (le_max_left _ (eLpNorm f p₁ μ)) (sub_nonneg.mpr hθ.2))
    (ENNReal.rpow_le_rpow (le_max_right (eLpNorm f p₀ μ) _) hθ.1)).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ.2) hθ.1,sub_add_cancel,
    ENNReal.rpow_one]

theorem third_exponent : ENNReal.ofReal (1-7/8) / 2 + ENNReal.ofReal (7/8) / (42/13) =
    (3:ℝ≥0∞)⁻¹ := by
  have h : (42/13:ℝ≥0∞) = ENNReal.ofReal (42/13) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  rw [h,← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_div_of_pos (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by norm_num),← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem rotation_exponent : (2:ℝ≥0∞)⁻¹ = (42/13)⁻¹ + (21/4)⁻¹ := by
  have h (a c : ℕ) (ha : 0 < a) (hc : 0 < c) : ((a:ℝ≥0∞)/c)⁻¹ = ENNReal.ofReal ((c:ℝ)/a) := by
    rw [ENNReal.inv_div (.inl (by simp)) (.inl (by exact_mod_cast hc.ne')),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast ha),ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have h₁ := h 42 13 (by norm_num) (by norm_num)
  have h₂ := h 21 4 (by norm_num) (by norm_num)
  push_cast at h₁ h₂
  rw [h₁,h₂,← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos two_pos]
  norm_num

section Continuity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) {f : M → ℝ}

theorem accLen_continuous : Continuous (accLen C) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    (scalar_continuous (smooth_T C (C.smooth_a i))).pow 2)

theorem fullLen_continuous (hf : SmoothScalar I f) : Continuous (fullLen C f) :=
  (gradLen_continuous C hf).add (timeLen_continuous C hf)

end Continuity

namespace Framed

variable {S : ℝ} {D : Framed S} {W : Window S} {b : ℝ}

/-- The third norm of `Ta` on a slice. -/
theorem acceleration_three (hc : D.Coefficients W b) (hb : b ≤ 1)
    (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (t : W.J) :
    D.norm W 3 (accLen (D.setting W)) t ≤ 4 * ENNReal.ofReal b +
      D.norm W (42/13) (temporalTimeLen (D.setting W)) t := by
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  have cA := spatialLen_continuous (D.setting W)
  have c₀ := temporalLen_continuous (D.setting W)
  have ca := lapseLen_continuous (D.setting W)
  have cT := accLen_continuous (D.setting W)
  have cn := gradLen_continuous (D.setting W) (smooth_T (D.setting W) (D.n_smooth W))
  obtain ⟨-,-,hA,-,-,h₀,-,ha,-,hTn⟩ := hc.slices.1 t
  have h₆₃ : (2:ℝ≥0∞)⁻¹ = 6⁻¹ + 3⁻¹ := inverse_three_six.trans (add_comm _ _)
  have h₂ : D.norm W 2 (accLen (D.setting W)) t ≤ 4 * ENNReal.ofReal b := by
    refine (slice_add one_le_two (cn.const_mul 2) ((cA.add c₀).mul ca)
      (fun z => Real.sqrt_nonneg _) (fun z => ?_) t).trans ?_
    · refine (accLen_split _ z).trans (add_le_add_left
        (mul_le_mul_of_nonneg_right ?_ (gradLen_nonneg _ _ _)) _)
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [(hn z).1]))]
      exact (inv_anti₀ (by norm_num) (hn z).1).trans_eq (by norm_num)
    · have h₃ : D.norm W 2 (fun z => 2 * gradLen (D.setting W)
          ((D.setting W).T (D.n W)) z) t ≤ 2 * ENNReal.ofReal b := by
        refine ((eLpNorm_const_smul (2:ℝ) _ _ _).trans_le ?_)
        rw [Real.enorm_of_nonneg zero_le_two,ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hTn _
      have h₄ : D.norm W 2 (fun z => (spatialLen (D.setting W) z + temporalLen (D.setting W) z) *
          lapseLen (D.setting W) z) t ≤ 2 * ENNReal.ofReal b := by
        refine (slice_product (cA.add c₀) ca h₆₃ t).trans ((mul_le_mul' ((slice_add (by norm_num) cA
          c₀ (fun z => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (fun z => le_rfl)
          t).trans (add_le_add hA h₀)) ha).trans ?_)
        rw [← two_mul]
        exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr hb)
      refine (add_le_add h₃ h₄).trans_eq ?_
      ring
  have h := interpolation_max (μ := D.μ (D.time W t)) (f := fun x => accLen (D.setting W) (t,x))
    (cT.comp hr).norm.measurable (θ := 7/8) ⟨by norm_num,by norm_num⟩ third_exponent
  refine h.trans (max_le (h₂.trans le_self_add) (le_trans ?_ le_add_self))
  refine eLpNorm_mono_real fun x => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ accLen (D.setting W) (t,x) from Real.sqrt_nonneg _)]
  exact accLen_le _ _

/-- The mixed norm of `Ta`. -/
theorem acceleration_mixed (hc : D.Coefficients W b) (hb : b ≤ 1)
    (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) :
    D.mixed W 2 3 (accLen (D.setting W)) ≤ 5 * ENNReal.ofReal b := by
  refine (timeNorm_mono (acceleration_three hc hb hn)).trans ((timeNorm_add measurable_const
    (D.slice_sup W (temporalTimeLen_continuous _) ?_).1 one_le_two).trans ?_)
  · refine (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))).mpr ?_
    norm_num
  · refine (add_le_add (timeNorm_le D.le_one fun t => le_rfl) hc.times.2).trans_eq ?_
    ring

end Framed

namespace Data

variable {S : ℝ} {D : Data S} {W : Window S} {b K : ℝ} {f : W.J × Space → ℝ}

/-- The slice norms of the first derivatives between the second and the sixth. -/
theorem gradLen_between (hS : D.Sobolev W K) (hK : 1 ≤ K) (hf : Test A f) {p : ℝ≥0∞}
    (h₂ : 2 ≤ p) (h₆ : p ≤ 6) (t : W.J) : D.norm W p (gradLen (D.setting W) f) t ≤
      ENNReal.ofReal K * (D.Y W f + D.Z W f) := by
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  have hK' : 1 ≤ ENNReal.ofReal K := ENNReal.one_le_ofReal.mpr hK
  refine (norm_between ((gradLen_continuous (D.setting W) hf.smooth).comp hr).norm.measurable
    h₂ h₆).trans (max_le ?_ ?_)
  · exact ((slice_le_Z f t).trans le_add_self).trans (le_mul_of_one_le_left' hK')
  · exact (le_self_add.trans (six_le_Y hS hf t)).trans (mul_le_mul_right le_self_add _)

/-- The volume norm of the bound of one first-order term. -/
theorem otherTerm_total (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K) (hb : b ≤ 1)
    (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (hf : Test A f) (i : Fin 3) :
    D.total W 2 (otherTerm (D.setting W) f i) ≤
      ENNReal.ofReal (22 * K * b) * (D.Y W f + D.Z W f) := by
  have hn' (q) := (hn q).2
  have cA := spatialLen_continuous (D.setting W)
  have c₀ := temporalLen_continuous (D.setting W)
  have ct := temporalTimeLen_continuous (D.setting W)
  have cg := gradLen_continuous (D.setting W) hf.smooth
  have cT := timeLen_continuous (D.setting W) hf.smooth
  have ca := accLen_continuous (D.setting W)
  have cf := fullLen_continuous (D.setting W) hf.smooth
  have cu : Continuous fun q => 4 * (spatialLen (D.setting W) q +
      temporalLen (D.setting W) q) ^ 2 := continuous_const.mul ((cA.add c₀).pow 2)
  set κ := ENNReal.ofReal K with hκ
  set γ := ENNReal.ofReal b with hγ
  set y := D.Y W f with hy
  set z := D.Z W f with hz
  have hγ₁ : γ ≤ 1 := ENNReal.ofReal_le_one.mpr hb
  have e₁ : D.total W 2 (fun q => accLen (D.setting W) q * timeLen (D.setting W) f q) ≤
      5 * γ * (κ * y) :=
    (D.total_product W hn' ca cT two_ne_zero ENNReal.ofNat_ne_top (by norm_num) inverse_three_six
      fun t => le_add_self.trans (six_le_Y hS hf t)).trans
        (mul_le_mul_left (Framed.acceleration_mixed hc hb hn) _)
  have e₂ : D.total W 2 (fun q => temporalTimeLen (D.setting W) q * gradLen (D.setting W) f q) ≤
      γ * (κ * (y + z)) := by
    have hp : (1:ℝ≥0∞) ≤ 42/13 := by
      refine (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))).mpr ?_
      norm_num
    have h₂ : (2:ℝ≥0∞) ≤ 21/4 := by
      refine (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))).mpr ?_
      norm_num
    have h₆ : (21/4:ℝ≥0∞) ≤ 6 := by
      refine (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr ?_
      norm_num
    exact (D.total_product W hn' ct cg two_ne_zero ENNReal.ofNat_ne_top hp rotation_exponent
      (gradLen_between hS hK hf h₂ h₆)).trans (mul_le_mul_left hc.times.2 _)
  have e₃ : D.total W 2 (fun q => 4 * (spatialLen (D.setting W) q +
      temporalLen (D.setting W) q) ^ 2 * fullLen (D.setting W) f q) ≤ 16 * γ * (κ * y) := by
    refine (D.total_product_sup W hn' cu cf two_ne_zero ENNReal.ofNat_ne_top inverse_three_six
      (B₁ := 16 * γ) (B₂ := κ * y) (fun t => ?_) fun t => ?_).trans le_rfl
    · obtain ⟨-,-,hA,-,-,h₀,-⟩ := hc.slices.1 t
      have h₁ : D.norm W 6 (fun q => spatialLen (D.setting W) q + temporalLen (D.setting W) q) t ≤
          2 * γ := (Framed.slice_add (by norm_num) cA c₀ (fun z => add_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) (fun z => le_rfl) t).trans ((add_le_add hA h₀).trans_eq
          (two_mul _).symm)
      have h₂ : D.norm W 3 (fun q => 4 * (spatialLen (D.setting W) q +
          temporalLen (D.setting W) q) ^ 2) t = 4 * D.norm W 6 (fun q =>
            spatialLen (D.setting W) q + temporalLen (D.setting W) q) t ^ 2 := by
        refine (eLpNorm_const_smul (4:ℝ) _ _ _).trans ?_
        rw [Real.enorm_of_nonneg (by norm_num),ENNReal.ofReal_ofNat]
        refine congrArg (4 * ·) (Eq.trans ?_ (six_sq _))
        exact congrArg (fun F => eLpNorm F 3 _) (funext fun x => by
          rw [Real.norm_eq_abs,sq_abs])
      rw [h₂]
      calc _ ≤ 4 * (2 * γ) ^ 2 := mul_le_mul_right (pow_le_pow_left' h₁ 2) _
        _ = 16 * γ * γ := by ring
        _ ≤ 16 * γ := mul_le_of_le_one_right' hγ₁
    · exact (Framed.slice_add (by norm_num) cg cT (fun z => add_nonneg (gradLen_nonneg _ _ _)
        (timeLen_nonneg _ _ _)) (fun z => le_rfl) t).trans (six_le_Y hS hf t)
  refine (eLpNorm_mono_real fun q => otherTerm_le (D.setting W) q
    (Framed.quadratic D.toFramed W q) i).trans ?_
  refine (eLpNorm_add_le ((ca.mul cT).add (ct.mul cg)).aestronglyMeasurable
    (cu.mul cf).aestronglyMeasurable one_le_two).trans ?_
  refine (add_le_add ((eLpNorm_add_le (ca.mul cT).aestronglyMeasurable
    (ct.mul cg).aestronglyMeasurable one_le_two).trans (add_le_add e₁ e₂)) e₃).trans ?_
  have he : ENNReal.ofReal (22 * K * b) = 22 * κ * γ := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  rw [he]
  calc _ ≤ 5 * γ * (κ * y) + γ * (κ * (y + z)) + 16 * γ * (κ * y) + 21 * γ * (κ * z) :=
        le_self_add
    _ = _ := by ring

/-- **Lemma** `st:fd156-1:other-commutator`. -/
theorem other_commutator (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hK : 1 ≤ K) (hb : b ≤ 1)
    (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (hf : Test A f) :
    ∑ i, D.total W 2 (otherTerm (D.setting W) f i) ≤
      ENNReal.ofReal (66 * K * b) * (D.Y W f + D.Z W f) := by
  refine (Finset.sum_le_sum fun i _ => otherTerm_total hS hc hK hb hn hf i).trans_eq ?_
  have h : ENNReal.ofReal (66 * K * b) = 3 * ENNReal.ofReal (22 * K * b) := by
    rw [← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h]
  push_cast
  ring

end Data
end Curvature.ProductSlab
