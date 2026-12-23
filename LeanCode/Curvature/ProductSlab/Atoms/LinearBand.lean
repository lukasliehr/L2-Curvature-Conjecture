import Curvature.ProductSlab.Atoms.Annular
import Curvature.ProductSlab.Atoms.LeafSobolev
import Curvature.Sequence.Holder

/-!
# One band in the mixed gradient norm

Lemma `st:fd163-1:linear-band`. For negative bands this is the mixed bound of the data. For
`p ≥ 0` let `w = dF` and `u = |w|²` on a slice. The slice inequality for u gives
`‖w‖₁₂² ≤ 2K‖w‖₄‖dw‖₄`, and interpolation gives `‖w‖₇ ≤ (2K)^(9/28)‖w‖₄^(19/28)‖dw‖₄^(9/28)`. Hölder
in time and the two bounds in `L⁴` of the slab finish the proof.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Angular.Frequency (Sign)
open Wave (Point)
open Wave.Normal

variable {S : ℝ} {P : Product S}

/-- The first derivatives of the array `dF` are the second derivatives of F. -/
theorem Product.d_grad {F : Point 3 → ℂ} (hF : ContDiffOn ℝ ∞ F (strip 0 S)) {p : Point 3}
    (hp : p ∈ strip 0 S) (i j : Fin 3) : P.d i (P.grad F) p j = P.d i (P.d j F) p :=
  (P.d_clm (P.grad_smooth hF) hp i (PiLp.proj 2 (fun _ : Fin 3 => ℂ) j : _ →L[ℝ] ℂ)).symm

/-- The scalar `u = |dF|²` satisfies `|du| ≤ 2|dF||d²F|`. -/
theorem Product.grad_square {F : Point 3 → ℂ} (hF : ContDiffOn ℝ ∞ F (strip 0 S)) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Space) :
    ‖P.grad (fun p => ((‖P.grad F (t,p.2)‖ ^ 2 : ℝ) : ℂ)) (t,x)‖ ≤
      2 * (‖P.grad F (t,x)‖ * ‖P.grad₂ F (t,x)‖) := by
  have hp : (t,x) ∈ strip 0 S := ⟨ht,mem_univ x⟩
  have hw := (slice_smooth (P.grad_smooth hF) ht).differentiable (by simp) x
  have hd (i : Fin 3) : ‖P.d i (fun p => ((‖P.grad F (t,p.2)‖ ^ 2 : ℝ) : ℂ)) (t,x)‖ ≤
      2 * (‖P.grad F (t,x)‖ * ‖P.d i (P.grad F) (t,x)‖) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp x hw.hasFDerivAt.norm_sq).fderiv
    have he : P.d i (fun p => ((‖P.grad F (t,p.2)‖ ^ 2 : ℝ) : ℂ)) (t,x) =
        ((2 * inner ℝ (P.grad F (t,x)) (P.d i (P.grad F) (t,x)) : ℝ) : ℂ) := by
      refine (DFunLike.congr_fun h (P.e i (t,x))).trans ?_
      change ((2 • inner ℝ (P.grad F (t,x)) (P.d i (P.grad F) (t,x)) : ℝ) : ℂ) = _
      rw [two_smul,two_mul]
    rw [he,Complex.norm_real,norm_mul,Real.norm_two]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two
  have h₂ : ‖P.grad₂ F (t,x)‖ ^ 2 = ∑ i, ‖P.d i (P.grad F) (t,x)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ => by rw [P.d_grad hF hp,P.grad₂_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,mul_pow,h₂,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2).trans_eq ?_
  rw [mul_pow,mul_pow]

/-- The slice estimate for the first derivatives of a smooth field. -/
theorem Product.Estimates.slice_seven {ψ : Partition} {A : Point 3 → Entries} {K Λ : ℝ}
    (h : P.Estimates ψ A K) (hP : P.Regular Λ) {t : ℝ} (ht : t ∈ Icc 0 S) {F : Point 3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (strip 0 S))
    (h₄ : P.sliceNorm 4 (P.grad F) t < ⊤) :
    P.sliceNorm 7 (P.grad F) t ≤ ENNReal.ofReal (2 * K) ^ (9/28 : ℝ) *
      (P.sliceNorm 4 (P.grad F) t ^ (19/28 : ℝ) * P.sliceNorm 4 (P.grad₂ F) t ^ (9/28 : ℝ)) := by
  let w : Space → PiLp 2 fun _ : Fin 3 => ℂ := fun x => P.grad F (t,x)
  let u : Space → ℂ := fun x => ((‖w x‖ ^ 2 : ℝ) : ℂ)
  have hw : ContDiff ℝ ∞ w := slice_smooth (P.grad_smooth hF) ht
  have hw₂ : ContDiff ℝ ∞ fun x : Space => P.grad₂ F (t,x) := slice_smooth (P.grad₂_smooth hF) ht
  have hu : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp (hw.norm_sq ℝ)
  have hn (r : ℝ≥0∞) : eLpNorm u r (P.μ t) = eLpNorm w (r * 2) (P.μ t) ^ (2:ℝ) := by
    have h₁ := eLpNorm_norm_rpow (μ := P.μ t) (p := r) w zero_lt_two
    rw [ENNReal.ofReal_ofNat] at h₁
    rw [← h₁]
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    change ‖((‖w x‖ ^ 2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.rpow_two]
  have hu₂ : eLpNorm u 2 (P.μ t) < ⊤ := by
    rw [hn,show (2:ℝ≥0∞) * 2 = 4 by norm_num]
    exact ENNReal.rpow_lt_top_of_nonneg zero_le_two h₄.ne
  have h₁ := h.sobolev_smooth hP ht hu hu₂
  have h₂ : P.sliceNorm 2 (P.grad fun p => u p.2) t ≤
      2 * (P.sliceNorm 4 (P.grad F) t * P.sliceNorm 4 (P.grad₂ F) t) := by
    have h₃ : eLpNorm (fun x => ‖w x‖ * ‖P.grad₂ F (t,x)‖) 2 (P.μ t) ≤
        P.sliceNorm 4 (P.grad F) t * P.sliceNorm 4 (P.grad₂ F) t :=
      Initial.RowHolder.extended (by rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]; norm_num) hw.continuous.aestronglyMeasurable
        hw₂.continuous.aestronglyMeasurable (.of_forall fun x => (Real.norm_of_nonneg
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).le)
    have h₄ := eLpNorm_const_smul (2:ℝ) (fun x => ‖w x‖ * ‖P.grad₂ F (t,x)‖) 2 (P.μ t)
    rw [Real.enorm_of_nonneg zero_le_two,ENNReal.ofReal_ofNat] at h₄
    refine (eLpNorm_mono_real fun x => P.grad_square hF ht x).trans ?_
    exact h₄.trans_le (mul_le_mul_right h₃ 2)
  rw [hn,show (6:ℝ≥0∞) * 2 = 12 by norm_num] at h₁
  have h₅ : eLpNorm w 12 (P.μ t) ^ (2:ℝ) ≤ ENNReal.ofReal (2 * K) *
      (P.sliceNorm 4 (P.grad F) t * P.sliceNorm 4 (P.grad₂ F) t) := by
    refine (h₁.trans (mul_le_mul_right h₂ _)).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
    ring
  have h₆ : eLpNorm w 7 (P.μ t) ≤
      eLpNorm w 4 (P.μ t) ^ (1 - 9/14 : ℝ) * eLpNorm w 12 (P.μ t) ^ (9/14 : ℝ) := by
    refine Sequence.interpolation hw.continuous.norm.measurable (by constructor <;> norm_num) ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.div_eq_top]) (by simp),
      ENNReal.toReal_add (by simp [ENNReal.div_eq_top]) (by simp [ENNReal.div_eq_top]),
      ENNReal.toReal_div,ENNReal.toReal_div,ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_inv]
    norm_num
  refine h₆.trans ?_
  have h₇ : eLpNorm w 12 (P.μ t) ^ (9/14 : ℝ) = (eLpNorm w 12 (P.μ t) ^ (2:ℝ)) ^ (9/28 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [h₇]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow h₅ (by norm_num)) _).trans_eq ?_
  change P.sliceNorm 4 (P.grad F) t ^ _ * _ = _
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    show (19/28 : ℝ) = (1 - 9/14) + 9/28 by norm_num,
    ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  ring

theorem four_lintegral {α W : Type*} [MeasurableSpace α] [TopologicalSpace W] [ContinuousENorm W]
    (μ : Measure α) (f : α → W) : eLpNorm f 4 μ ^ (4:ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (4:ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),ENNReal.toReal_ofNat,
    ← ENNReal.rpow_mul,one_div_mul_cancel (by norm_num),ENNReal.rpow_one]

/-- For lapse at least 1/2 the norm in `L⁴(dt;L⁴)` is at most `2^(1/4)` times that in `L⁴(dℳ)`. -/
theorem Product.mixed_four {Λ : ℝ} (hP : P.Regular Λ) {W : Type*} [NormedAddCommGroup W]
    {U : Point 3 → W} (hU : AEStronglyMeasurable U (volume.restrict (strip 0 S))) :
    ∫⁻ t in Icc 0 S, P.sliceNorm 4 U t ^ (4:ℝ) ≤ 2 * eLpNorm U 4 P.vol ^ (4:ℝ) := by
  rw [four_lintegral,P.vol_slices (hU.enorm.pow_const _),← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_mono_ae' measurableSet_Icc (.of_forall fun t ht => ?_)
  rw [Product.sliceNorm,four_lintegral,← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  have hn := (hP.lapse (p := (t,x)) ⟨ht,mem_univ x⟩).1
  have h : (1:ℝ≥0∞) ≤ 2 * ENNReal.ofReal (P.n (t,x)) := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.one_le_ofReal.mpr (by linarith)
  calc ‖U (t,x)‖ₑ ^ (4:ℝ) = 1 * ‖U (t,x)‖ₑ ^ (4:ℝ) := (one_mul _).symm
    _ ≤ 2 * ENNReal.ofReal (P.n (t,x)) * ‖U (t,x)‖ₑ ^ (4:ℝ) := mul_le_mul_left h _
    _ = _ := mul_assoc _ _ _

/-- The mixed norm of the first derivatives in terms of the two norms in `L⁴(dℳ)`. -/
theorem Product.Estimates.mixed_seven {ψ : Partition} {A : Point 3 → Entries} {K Λ : ℝ}
    (h : P.Estimates ψ A K) (hP : P.Regular Λ) {F : Point 3 → ℂ}
    (hF : ContDiffOn ℝ ∞ F (strip 0 S)) (h₄ : eLpNorm (P.grad F) 4 P.vol < ⊤) :
    P.mixed 2 7 (P.grad F) ≤ ENNReal.ofReal (2 * K) ^ (9/28 : ℝ) *
      ((2 * eLpNorm (P.grad F) 4 P.vol ^ (4:ℝ)) ^ (19/28 : ℝ) *
        (2 * eLpNorm (P.grad₂ F) 4 P.vol ^ (4:ℝ)) ^ (9/28 : ℝ)) ^ (1/4 : ℝ) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 S)
  let a := P.sliceNorm 4 (P.grad F)
  let b := P.sliceNorm 4 (P.grad₂ F)
  let c := ENNReal.ofReal (2 * K) ^ (9/28 : ℝ)
  have h₁ := (P.grad_smooth hF).continuousOn.aestronglyMeasurable (μ := volume)
    (strip_measurable S)
  have h₂ := (P.grad₂_smooth hF).continuousOn.aestronglyMeasurable (μ := volume)
    (strip_measurable S)
  have ha : AEMeasurable a ν := P.sliceNorm_measurable h₁ (by norm_num) (by norm_num)
  have hb : AEMeasurable b ν := P.sliceNorm_measurable h₂ (by norm_num) (by norm_num)
  have ia := P.mixed_four hP h₁
  have ib := P.mixed_four hP h₂
  have hfin : ∀ᵐ t ∂ν, a t < ⊤ := by
    have h₅ : ∫⁻ t, a t ^ (4:ℝ) ∂ν ≠ ⊤ := (ia.trans_lt (ENNReal.mul_lt_top (by simp)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₄.ne))).ne
    filter_upwards [ae_lt_top' (ha.pow_const _) h₅] with t ht
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp ht
  let G : ℝ → ℝ≥0∞ := fun t => c * (a t ^ (19/28 : ℝ) * b t ^ (9/28 : ℝ))
  have hG : AEMeasurable G ν := ((ha.pow_const _).mul (hb.pow_const _)).const_mul c
  have h₆ : P.mixed 2 7 (P.grad F) ≤ eLpNorm G 2 ν := by
    refine eLpNorm_mono_enorm_ae ?_
    filter_upwards [hfin,ae_restrict_mem measurableSet_Icc] with t ht ht'
    rw [enorm_eq_self,enorm_eq_self]
    exact h.slice_seven hP ht' hF ht
  have h₇ : eLpNorm G 2 ν ≤ eLpNorm G 4 ν := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      hG.aestronglyMeasurable).trans (mul_le_of_le_one_right' ?_)
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
    exact ENNReal.ofReal_le_one.mpr P.le_one
  have h₈ : eLpNorm G 4 ν = c * (∫⁻ t, (a t ^ (4:ℝ)) ^ (19/28 : ℝ) *
      (b t ^ (4:ℝ)) ^ (9/28 : ℝ) ∂ν) ^ (1/4 : ℝ) := by
    have h₉ : ∫⁻ t, ‖G t‖ₑ ^ (4:ℝ) ∂ν = c ^ (4:ℝ) * ∫⁻ t, (a t ^ (4:ℝ)) ^ (19/28 : ℝ) *
        (b t ^ (4:ℝ)) ^ (9/28 : ℝ) ∂ν := by
      have hi : AEMeasurable (fun t => (a t ^ (4:ℝ)) ^ (19/28 : ℝ) *
          (b t ^ (4:ℝ)) ^ (9/28 : ℝ)) ν :=
        ((ha.pow_const _).pow_const _).mul ((hb.pow_const _).pow_const _)
      rw [← lintegral_const_mul'' _ hi]
      refine lintegral_congr fun t => ?_
      have he (x : ℝ≥0∞) (y : ℝ) : (x ^ y) ^ (4:ℝ) = (x ^ (4:ℝ)) ^ y := by
        rw [← ENNReal.rpow_mul,← ENNReal.rpow_mul,mul_comm]
      rw [enorm_eq_self,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),he (a t),he (b t)]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),ENNReal.toReal_ofNat,
      h₉,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num),ENNReal.rpow_one]
  refine h₆.trans (h₇.trans (h₈.trans_le (mul_le_mul_right (ENNReal.rpow_le_rpow ?_
    (by norm_num)) c)))
  refine (ENNReal.lintegral_mul_norm_pow_le (ha.pow_const _) (hb.pow_const _) (by norm_num)
    (by norm_num) (by norm_num)).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow ia (by norm_num)) (ENNReal.rpow_le_rpow ib (by norm_num))

/-- The numerical constant for a nonnegative band. -/
theorem band_constant {K q : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q) :
    (2 * K) ^ (9/28 : ℝ) * ((2 * (K * 2 ^ (-q / 2)) ^ (4:ℝ)) ^ (19/28 : ℝ) *
      (2 * (K * 2 ^ (q / 2)) ^ (4:ℝ)) ^ (9/28 : ℝ)) ^ (1/4 : ℝ) ≤
        8 * K ^ (10/7 : ℝ) * 2 ^ (-|q| / 14) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let L := Real.logb 2 K
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two hK
  have hKL : K = 2 ^ L := (Real.rpow_logb zero_lt_two (by norm_num) hK₀).symm
  rw [hKL,abs_of_nonneg hq]
  have h₂ : (0:ℝ) < 2 := zero_lt_two
  have e₁ (x y : ℝ) : (2:ℝ) ^ x * 2 ^ y = 2 ^ (x + y) := (Real.rpow_add h₂ x y).symm
  have e₂ (x : ℝ) : 2 * (2:ℝ) ^ x = 2 ^ (1 + x) := by rw [Real.rpow_add h₂,Real.rpow_one]
  have e₃ (x y : ℝ) : ((2:ℝ) ^ x) ^ y = 2 ^ (x * y) := (Real.rpow_mul h₂.le x y).symm
  have e₄ : (8:ℝ) = 2 ^ (3:ℝ) := by norm_num
  rw [e₄]
  simp only [e₁,e₂,e₃]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  linarith

/-- **Lemma** `st:fd163-1:linear-band`. The mixed norm `L²(dt;L⁷)` of the first derivatives of one
band, for either sign and for the complex or the real part. -/
theorem linear_band {K : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (D : AtomData P K X) (R : Convention)
    (σ : Sign) (p : ℤ) {f : Space → ℂ} (h : MemLp (weighted f) 2 volume) :
    P.mixed 2 7 (P.grad (P.band D.ψ R σ f p)) ≤
      ENNReal.ofReal (8 * K ^ (10/7 : ℝ) * 2 ^ (-|(p:ℝ)| / 14)) * D.ψ.mass f p := by
  have hK := D.one_le
  obtain ⟨hF,h₁,-,h₂,h₃⟩ := annular_bands D R σ p h
  rcases lt_or_ge p 0 with hp | hp
  · refine (h₃ hp).2.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hp' : (p:ℝ) < 0 := by exact_mod_cast hp
    rw [abs_of_neg hp',neg_neg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_two _)
    have h₄ : K ≤ K ^ (10/7 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one K]
      exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
    have h₅ : 0 ≤ K ^ (10/7 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hK) _
    linarith
  · obtain ⟨h₄,h₅⟩ := h₂ hp
    have hp' : (0:ℝ) ≤ p := by exact_mod_cast hp
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    let m := D.ψ.mass f p
    let x := K * 2 ^ (-(p:ℝ) / 2)
    let y := K * 2 ^ ((p:ℝ) / 2)
    have hx : 0 ≤ x := mul_nonneg hK₀ (Real.rpow_nonneg zero_le_two _)
    have hy : 0 ≤ y := mul_nonneg hK₀ (Real.rpow_nonneg zero_le_two _)
    have e {z : ℝ} (hz : 0 ≤ z) : 2 * (ENNReal.ofReal z * m) ^ (4:ℝ) =
        ENNReal.ofReal (2 * z ^ (4:ℝ)) * m ^ (4:ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_rpow_of_nonneg hz (by norm_num),ENNReal.ofReal_ofNat,mul_assoc]
    refine (D.estimates.mixed_seven D.regular hF h₁.2).trans ?_
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow (mul_le_mul'
      (ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.rpow_le_rpow h₄ (by norm_num)) 2)
        (by norm_num))
      (ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.rpow_le_rpow h₅ (by norm_num)) 2)
        (by norm_num))) (by norm_num)) _).trans ?_
    change _ * ((2 * (ENNReal.ofReal x * m) ^ (4:ℝ)) ^ (19/28 : ℝ) *
      (2 * (ENNReal.ofReal y * m) ^ (4:ℝ)) ^ (9/28 : ℝ)) ^ (1/4 : ℝ) ≤ _ * m
    have hm : (m ^ (4:ℝ)) ^ (19/28 : ℝ) * (m ^ (4:ℝ)) ^ (9/28 : ℝ) = m ^ (4:ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (19/28 + 9/28 : ℝ) = 1 by norm_num,ENNReal.rpow_one]
    have hx' : 0 ≤ 2 * x ^ (4:ℝ) := by positivity
    have hy' : 0 ≤ 2 * y ^ (4:ℝ) := by positivity
    have h₆ : ENNReal.ofReal (2 * K) ^ (9/28 : ℝ) *
        ((2 * (ENNReal.ofReal x * m) ^ (4:ℝ)) ^ (19/28 : ℝ) *
          (2 * (ENNReal.ofReal y * m) ^ (4:ℝ)) ^ (9/28 : ℝ)) ^ (1/4 : ℝ) =
        ENNReal.ofReal ((2 * K) ^ (9/28 : ℝ) * ((2 * x ^ (4:ℝ)) ^ (19/28 : ℝ) *
          (2 * y ^ (4:ℝ)) ^ (9/28 : ℝ)) ^ (1/4 : ℝ)) * m := by
      rw [e hx,e hy,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 19/28),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9/28),mul_mul_mul_comm,hm,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num),ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hx' (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hy' (by norm_num),← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [h₆]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (band_constant hK hp')) m

end Curvature.ProductSlab.FixedPhase
