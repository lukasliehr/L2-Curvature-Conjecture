import Curvature.Recovery.Entry.EnergySlice

/-!
# Testing the lapse-weighted source

Lemma `st:fd171-2:energy`. On a leaf the equation `-Δ(n²F) = n²R` is tested with compact smooth
functions. The weights `n²` and `n⁻²` act on `E` with the constants `D` and `4D`, by the leaf
Sobolev inequality and the bound of the acceleration in `L³`. The density of the tests gives
`‖d(n²F)‖₂ ≤ D ‖R‖` in `Ḣ⁻¹`, also at zero, and the inverse weight returns to `F`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace)
open DivCurl (arrayNorm)
open Framed (len slice_smooth)
open GlobalChart (sobolevFactor)
open ReferenceLapse (one_le_sobolev)
open Sobolev.Homogeneous (Test)

variable {Λ L S m s t : ℝ} {f G : ChartPoint → ℝ} {z : ChartPoint}

namespace Framed

variable (B : Framed s)

/-- The frame derivatives on a leaf with values in `ℝ³`. -/
def row (t : ℝ) (f : ChartPoint → ℝ) (x : ChartSpace) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => B.ds f i (t,x)

theorem row_size (t : ℝ) (f : ChartPoint → ℝ) :
    eLpNorm (B.row t f) 2 (B.leaf t) = B.leafSize t 2 (B.ds f) := by
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [EuclideanSpace.norm_eq,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem row_memLp (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s)
    (h : B.leafSize t 2 (B.ds f) < ⊤) : MemLp (B.row t f) 2 (B.leaf t) :=
  ⟨((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (slice_smooth (B.ds_smooth hf i) ht).continuous)).aestronglyMeasurable,
      (B.row_size t f).trans_lt h⟩

/-- Integration by parts for the frame derivatives and a compact smooth test. -/
theorem green_tests (hG : ContDiffOn ℝ ∞ G (slab s)) (ht : t ∈ Icc 0 s) (φ : Test ℝ) :
    ∫ x, ∑ i, B.ds G i (t,x) * B.ds (fun z => φ z.2) i (t,x) ∂B.leaf t =
      ∫ x, -B.lap G (t,x) * φ x ∂B.leaf t := by
  have hY : ContDiffOn ℝ ∞ (fun y => ∑ i, B.ds G i y • (B.e i.succ y).2) (slab s) :=
    .sum fun i _ => (B.ds_smooth hG i).smul (B.e_smooth i.succ).snd
  have h := B.metricFamily.leaf_parts hY ht φ
  have h₁ (x : ChartSpace) : B.leafDivergence (fun y => ∑ i, B.ds G i y • (B.e i.succ y).2) (t,x) =
      B.lap G (t,x) := by
    rw [B.leafDivergence_frame (fun i => B.ds_smooth hG i) ⟨ht,mem_univ x⟩,lap]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (B.ds G i (t,x))]
  have h₂ (x : ChartSpace) : fderiv ℝ φ x (∑ i, B.ds G i (t,x) • (B.e i.succ (t,x)).2) =
      ∑ i, B.ds G i (t,x) * B.ds (fun z => φ z.2) i (t,x) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,smul_eq_mul,← B.fderiv_slice (test_slab s φ) ht x i]
  simp only [h₁,h₂] at h
  simp only [neg_mul,integral_neg,h,neg_neg]

variable {B} (H : B.Comparison Λ) (ht : t ∈ Icc 0 s)
include H ht

/-- A smooth function in `E` whose gradient pairs with the tests with the constant `K` has gradient
size at most `K`. The case of gradient zero is included. -/
theorem size_le_of_tests (hf : ContDiffOn ℝ ∞ f (slab s)) (hE : EnergySlice t f) {K : ℝ≥0∞}
    (hK : ∀ φ : Test ℝ, ENNReal.ofReal
      |∫ x, ∑ i, B.ds f i (t,x) * B.ds (fun z => φ z.2) i (t,x) ∂B.leaf t| ≤
        K * B.leafSize t 2 (B.ds fun z => φ z.2)) : B.leafSize t 2 (B.ds f) ≤ K := by
  rcases eq_or_ne K ⊤ with rfl | hK₀
  · exact le_top
  have hF := B.row_memLp hf ht (energy_finite H hf ht hE)
  have hT (φ : Test ℝ) := B.row_memLp (test_slab s φ) ht
    (energy_finite H (test_slab s φ) ht (.test t φ))
  let g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (B.leaf t) := hF.toLp _
  let q (φ : Test ℝ) : Lp (EuclideanSpace ℝ (Fin 3)) 2 (B.leaf t) := (hT φ).toLp _
  have hq (φ : Test ℝ) : ⟪q φ,g⟫ ≤ K.toReal * ‖q φ‖ := by
    have h₁ : ⟪q φ,g⟫ =
        ∫ x, ∑ i, B.ds f i (t,x) * B.ds (fun z => φ z.2) i (t,x) ∂B.leaf t := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hT φ).coeFn_toLp,hF.coeFn_toLp] with x h h'
      rw [h,h',PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => rfl
    refine (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mp ?_
    rw [h₁,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hK₀,ofReal_norm,
      Lp.enorm_toLp,B.row_size]
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (hK φ)
  have hc : IsClosed {y : Lp (EuclideanSpace ℝ (Fin 3)) 2 (B.leaf t) |
      ⟪y,g⟫ ≤ K.toReal * ‖y‖} :=
    isClosed_le (continuous_id.inner continuous_const) (continuous_const.mul continuous_norm)
  have hg : g ∈ closure (Set.range q) := by
    refine EMetric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨φ,hφ⟩ := energy_approx H hf ht hE hε
    refine ⟨q φ,⟨φ,rfl⟩,lt_of_eq_of_lt ?_ hφ⟩
    rw [edist_eq_enorm_sub,← MemLp.toLp_sub,Lp.enorm_toLp,← B.row_size]
    refine congrArg (fun u => eLpNorm u 2 (B.leaf t)) (funext fun x => ?_)
    ext i
    exact (B.ds_sub hf (test_slab s φ) ⟨ht,mem_univ x⟩ i).symm
  have h : ⟪g,g⟫ ≤ K.toReal * ‖g‖ :=
    (hc.closure_subset_iff.mpr (Set.range_subset_iff.mpr hq)) hg
  rw [real_inner_self_eq_norm_mul_norm] at h
  have h' : ‖g‖ ≤ K.toReal := by
    rcases (norm_nonneg g).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      exact ENNReal.toReal_nonneg
    · exact le_of_mul_le_mul_right h h₀
  rw [← B.row_size,← Lp.enorm_toLp hF,← ofReal_norm,← ENNReal.ofReal_toReal hK₀]
  exact ENNReal.ofReal_le_ofReal h'

/-- Multiplication by a bounded weight with `dw = κwa` on `E`. -/
theorem weight_bound {w : ChartPoint → ℝ} {c κ α : ℝ} (hw : ContDiffOn ℝ ∞ w (slab s))
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hσ : 0 ≤ sobolevFactor Λ) (hwc : ∀ z ∈ slab s, |w z| ≤ c)
    (hκ : |κ| ≤ 2) (hd : ∀ z ∈ slab s, ∀ i, B.ds w i z = κ * w z * B.a i z)
    (ha : B.leafSize t 3 B.a ≤ ENNReal.ofReal α) (hf : ContDiffOn ℝ ∞ f (slab s))
    (hE : EnergySlice t f) :
    B.leafSize t 2 (B.ds fun z => w z * f z) ≤
        ENNReal.ofReal (c * (1 + 2*α*sobolevFactor Λ)) * B.leafSize t 2 (B.ds f) ∧
      EnergySlice t fun z => w z * f z := by
  let Q : Fin 3 → ChartPoint → ℝ := fun i z => f z * B.a i z
  let V : Fin 3 → ChartPoint → ℝ := fun i z => B.ds f i z + κ * Q i z
  have hQ : BorelArray s fun i z => κ * Q i z := .of_continuous fun i =>
    (contDiffOn_const.mul (hf.mul (B.a_smooth i))).continuousOn
  have hdf : BorelArray s (B.ds f) := .of_continuous fun i => (B.ds_smooth hf i).continuousOn
  have h₁ : B.leafSize t 2 (B.ds fun z => w z * f z) ≤ ENNReal.ofReal c * B.leafSize t 2 V := by
    refine Fields.leafSize_scale ht hc fun y hy => ?_
    have h : len (B.ds fun z => w z * f z) y = |w y| * len V y := by
      refine Eq.trans (congrArg arrayNorm (funext fun i => ?_))
        (arrayNorm_smul (w y) fun i => V i y)
      rw [B.ds_mul hw hf hy i,hd y hy i]
      ring
    rw [h]
    exact mul_le_mul_of_nonneg_right (hwc y hy) (len_nonneg _ _)
  have h₂ : B.leafSize t 2 V ≤ B.leafSize t 2 (B.ds f) +
      B.leafSize t 2 fun i z => κ * Q i z := by
    have h := Fields.leafSize_sum (B := B.toFields) (t := t) (z := 2) (W := V)
      (Q := ![B.ds f,fun i z => κ * Q i z]) (fun j => by fin_cases j <;> assumption) ht
      (fun y _ => by
        rw [Fin.sum_univ_two]
        exact DivCurl.arrayNorm_add _ _) one_le_two
    exact h.trans_eq (Fin.sum_univ_two _)
  have h₃ : B.leafSize t 2 (fun i z => κ * Q i z) ≤ ENNReal.ofReal 2 * B.leafSize t 2 Q :=
    Fields.leafSize_scale ht two_pos.le fun y _ => (arrayNorm_smul κ fun i => Q i y).trans_le
      (mul_le_mul_of_nonneg_right hκ (len_nonneg _ _))
  have h₄ : B.leafSize t 2 Q ≤ B.leafSize t 6 (fun _ : Unit => f) * B.leafSize t 3 B.a :=
    Fields.leafSize_product (.of_continuous fun _ => hf.continuousOn)
      (.of_continuous fun i => (B.a_smooth i).continuousOn) ht
      (fun y _ => ((arrayNorm_smul (f y) fun i => B.a i y).trans
        (congrArg (· * _) (DivCurl.arrayNorm_scalar _).symm)).le)
      (reciprocal_add (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h₆ := energy_leaf_sobolev H hf ht hE
  have hN := energy_finite H hf ht hE
  set N := B.leafSize t 2 (B.ds f)
  have hb : B.leafSize t 2 (B.ds fun z => w z * f z) ≤
      ENNReal.ofReal (c * (1 + 2*α*sobolevFactor Λ)) * N :=
    calc _ ≤ ENNReal.ofReal c * (N + ENNReal.ofReal 2 *
          (ENNReal.ofReal (sobolevFactor Λ) * N * ENNReal.ofReal α)) :=
        h₁.trans (mul_le_mul_right (h₂.trans (add_le_add le_rfl (h₃.trans
          (mul_le_mul_right (h₄.trans (mul_le_mul' h₆ ha)) _)))) _)
      _ = _ := by
        rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_one]
        ring
  refine ⟨hb,energy_of_finite H (hw.mul hf) ht ?_ (hb.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN))⟩
  refine (Fields.leafSize_scale (U := fun _ : Unit => fun z => w z * f z)
    (V := fun _ : Unit => f) ht hc fun y hy => ?_).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (h₆.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)))
  refine (DivCurl.arrayNorm_scalar _).trans_le ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hwc y hy) (abs_nonneg _)).trans_eq
    (congrArg (c * ·) (DivCurl.arrayNorm_scalar _).symm)

end Framed

namespace LowForcingData

variable (D : LowForcingData Λ L S m)

theorem square_smooth : ContDiffOn ℝ ∞ (fun y => D.n y ^ 2) (slab S) := D.lapse_smooth.pow 2

theorem square_pos (hz : z ∈ slab S) : 0 < D.n z ^ 2 :=
  pow_pos ((by norm_num : (0:ℝ) < 1/2).trans_le (D.lapse z hz).1) 2

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun y => (D.n y ^ 2)⁻¹) (slab S) :=
  D.square_smooth.inv fun _ hz => (D.square_pos hz).ne'

/-- `d(n²) = 2n²a`. -/
theorem ds_square (hz : z ∈ slab S) (i : Fin 3) :
    D.ds (fun y => D.n y ^ 2) i z = 2 * D.n z ^ 2 * D.a i z := by
  have h := D.ds_mul D.lapse_smooth D.lapse_smooth hz i
  rw [D.ds_congr hz (fun y _ => sq (D.n y)) i,h,D.ds_lapse hz i]
  have ha : D.a i z = D.aa i z := D.log_lapse hz i
  rw [ha]
  ring

/-- `d(n⁻²) = -2n⁻²a`. -/
theorem ds_inverse (hz : z ∈ slab S) (i : Fin 3) :
    D.ds (fun y => (D.n y ^ 2)⁻¹) i z = -2 * (D.n z ^ 2)⁻¹ * D.a i z := by
  have hn := (D.square_pos hz).ne'
  have h := D.ds_mul D.square_smooth D.inverse_smooth hz i
  have h₁ : D.ds (fun y => D.n y ^ 2 * (D.n y ^ 2)⁻¹) i z = 0 := by
    refine (D.ds_congr hz (h := fun _ => 1)
      (fun y hy => mul_inv_cancel₀ (D.square_pos hy).ne') i).trans ?_
    change fderivWithin ℝ (fun _ => (1:ℝ)) (slab S) z _ = 0
    rw [fderivWithin_const_apply]
    rfl
  rw [h₁,D.ds_square hz i] at h
  refine mul_left_cancel₀ hn ?_
  linear_combination -h

/-- The leaf estimate of `st:fd171-2:energy`, also at the value infinity of the dual norm. -/
theorem weighted_leaf {F R : ChartPoint → ℝ} (hF : ContDiffOn ℝ ∞ F (slab S))
    (he : ∀ z ∈ slab S, -D.lap (fun y => D.n y ^ 2 * F y) z = D.n z ^ 2 * R z)
    (ht : t ∈ Icc 0 S) (hE : EnergySlice t F) : D.leafSize t 2 (D.ds F) ≤
      ENNReal.ofReal (4 * (1 + 4*L*sobolevFactor Λ)^2) * D.scalarDual t R := by
  have H := D.compared
  have hσ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev D.one_le_Λ)
  have hL : 0 ≤ L := zero_le_one.trans D.one_le_L
  have ha : D.leafSize t 3 D.a ≤ ENNReal.ofReal (2*L) :=
    (H.leafSize_le (fun j => (D.a_smooth j).continuousOn) (by norm_num) ht).trans
      ((D.acceleration_bound (by norm_num)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (by positivity) D.small)))
  have hw (z : ChartPoint) (hz : z ∈ slab S) : |D.n z ^ 2| ≤ 1 := by
    rw [abs_of_pos (D.square_pos hz)]
    exact pow_le_one₀ ((by norm_num : (0:ℝ) ≤ 1/2).trans (D.lapse z hz).1) (D.lapse z hz).2
  have hw' (z : ChartPoint) (hz : z ∈ slab S) : |(D.n z ^ 2)⁻¹| ≤ 4 := by
    rw [abs_of_pos (inv_pos.mpr (D.square_pos hz))]
    refine inv_le_of_inv_le₀ (by norm_num) ?_
    have h := pow_le_pow_left₀ (by norm_num) (D.lapse z hz).1 2
    norm_num at h ⊢
    exact h
  set K : ℝ := 1 + 4*L*sobolevFactor Λ with hKd
  have hK : 0 ≤ K := by positivity
  have hK₁ : 1 * (1 + 2*(2*L)*sobolevFactor Λ) = K := by rw [hKd]; ring
  have hK₄ : 4 * (1 + 2*(2*L)*sobolevFactor Λ) = 4*K := by rw [hKd]; ring
  have h₂ : |(2:ℝ)| ≤ 2 := (abs_of_pos two_pos).le
  have h₂' : |(-2:ℝ)| ≤ 2 := by rw [abs_neg]; exact h₂
  have hG := D.square_smooth.mul hF
  have hGE := (Framed.weight_bound H ht D.square_smooth zero_le_one (by positivity) hσ hw h₂
    (fun z hz i => D.ds_square hz i) ha hF hE).2
  have h₁ : D.leafSize t 2 (D.ds fun y => D.n y ^ 2 * F y) ≤
      ENNReal.ofReal K * D.scalarDual t R := by
    refine Framed.size_le_of_tests H ht hG hGE fun φ => ?_
    have hs := slice_smooth D.square_smooth ht
    let ψ : Test ℝ := ⟨fun x => D.n (t,x) ^ 2 * φ x,hs.mul φ.contDiff,
      φ.hasCompactSupport.mul_left,subset_univ _⟩
    have hψ : D.gradSize t ψ ≤ ENNReal.ofReal K * D.leafSize t 2 (D.ds fun z => φ z.2) := by
      have h := (Framed.weight_bound H ht D.square_smooth zero_le_one (by positivity) hσ hw h₂
        (fun z hz i => D.ds_square hz i) ha (test_slab S φ) (.test t φ)).1
      rw [hK₁] at h
      exact (D.gradSize_slice (D.square_smooth.mul (test_slab S φ)) ht).trans_le h
    have hi : ∫ x, -D.lap (fun y => D.n y ^ 2 * F y) (t,x) * φ x ∂D.leaf t =
        ∫ x, R (t,x) * ψ x ∂D.leaf t := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      change -D.lap (fun y => D.n y ^ 2 * F y) (t,x) * φ x = R (t,x) * (D.n (t,x) ^ 2 * φ x)
      rw [he (t,x) ⟨ht,mem_univ x⟩]
      ring
    rw [D.green_tests hG ht φ,hi]
    refine ((H.toMetricFamily.scalarDual_le_iff ht).mp le_rfl ψ).trans
      ((mul_le_mul_right hψ _).trans_eq ?_)
    ring
  have h₃ := (Framed.weight_bound H ht D.inverse_smooth (by norm_num) (by positivity) hσ hw' h₂'
    (fun z hz i => D.ds_inverse hz i) ha hG hGE).1
  rw [hK₄] at h₃
  have h₄ : D.leafSize t 2 (D.ds F) =
      D.leafSize t 2 (D.ds fun z => (D.n z ^ 2)⁻¹ * (D.n z ^ 2 * F z)) := by
    have hc (y : ChartPoint) (hy : y ∈ slab S) (i : Fin 3) : D.ds F i y =
        D.ds (fun z => (D.n z ^ 2)⁻¹ * (D.n z ^ 2 * F z)) i y :=
      D.ds_congr hy (fun z hz => (inv_mul_cancel_left₀ (D.square_pos hz).ne' _).symm) i
    exact le_antisymm
      (Fields.leafSize_mono ht fun y hy => (congrArg arrayNorm (funext (hc y hy))).le)
      (Fields.leafSize_mono ht fun y hy => (congrArg arrayNorm (funext (hc y hy))).ge)
  rw [h₄]
  refine h₃.trans ((mul_le_mul_right h₁ _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  exact congrArg (fun r => ENNReal.ofReal r * D.scalarDual t R) (by ring)

end LowForcingData

/-- **Lemma** `st:fd171-2:energy`. The function `F` with `-Δ(n²F) = n²R` on the closed slab, whose
slices lie in `E` for almost every time, is controlled by `R` in `L²_t Ḣ⁻¹` with the factor
`D = 1 + 4LC_S`. For `‖R‖ = ∞` the second bound holds trivially. -/
theorem lapse_weighted_energy (D : LowForcingData Λ L S m) {F R : ChartPoint → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slab S)) (hR : ContDiffOn ℝ ∞ R (slab S))
    (he : ∀ z ∈ slab S, -D.lap (fun y => D.n y ^ 2 * F y) z = D.n z ^ 2 * R z)
    (hE : ∀ᵐ t ∂volume.restrict (Icc 0 S), EnergySlice t F) :
    D.bulk (D.ds F) ≤ D.mixed 2 2 (D.ds F) ∧
      D.mixed 2 2 (D.ds F) ≤
        ENNReal.ofReal (4 * (1 + 4*L*sobolevFactor Λ)^2) * D.mixedDual R ∧
      D.mixed 2 6 (fun _ : Unit => F) ≤
        ENNReal.ofReal (sobolevFactor Λ) * D.mixed 2 2 (D.ds F) := by
  have H := D.compared
  have hd : BorelArray S (D.ds F) := .of_continuous fun i => (D.ds_smooth hF i).continuousOn
  have ht : ∀ᵐ t ∂volume.restrict (Icc 0 S), t ∈ Icc 0 S := ae_restrict_mem measurableSet_Icc
  refine ⟨(H.bulk_bounds hd).1,?_,?_⟩
  · rw [Fields.mixed_leafSize,Fields.mixedDual_eq,
      ← ProductSlab.TimeNorms.const_mul (H.scalarDual_aemeasurable hR.continuousOn) two_ne_zero]
    refine ProductSlab.TimeNorms.mono ?_
    filter_upwards [hE,ht] with t h ht using D.weighted_leaf hF he ht h
  · rw [Fields.mixed_leafSize,Fields.mixed_leafSize,
      ← ProductSlab.TimeNorms.const_mul (H.leafSize_aemeasurable hd 2) two_ne_zero]
    refine ProductSlab.TimeNorms.mono ?_
    filter_upwards [hE,ht] with t h ht using Framed.energy_leaf_sobolev H hF ht h

end Curvature.Optical.Lapse
