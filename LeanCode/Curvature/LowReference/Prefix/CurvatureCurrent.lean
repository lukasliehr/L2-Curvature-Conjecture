import Curvature.Geometry.ComparableCoordinates
import Curvature.LowReference.Prefix.CurvatureBalance
import Curvature.LowReference.Prefix.CurvaturePoint
import Curvature.ProductSlab.Sources.Mixed
import Curvature.Strategy.Provisional.Normal
import Curvature.Strategy.Selected.PrefixNorms

/-!
# The Bel current on the regions of a framed product

For `st:fd180-2:curvature`. A framed product in vacuum and maximal gauge with a comparable metric,
a lapse between 1/2 and 1 and a bounded second form is a normal product with complete leaves. The
current `J = -Q(·,T,T,T)^♯` satisfies the hypotheses of the balance for a finite energy. Hence the
energy `|R|²/8` of the upper cap and the flux `|R(·,·,·,L)|²/4` through the face are at most the
energy of the lower cap and the integral of `3|a||R|²/8 + 3|Q_{ij00}k^{ij}|`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse.Framed

open Angular (Space)
open Bel (ChartPoint ChartSpace)
open Connection (sign)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Optical.PhaseSlab (sliceVolume)
open ProductSlab (NormalProduct)

variable {s : ℝ} (B : Framed s) {Λ K : ℝ} {z : ChartPoint}

/-- The contraction `∑_{ij} Q_{ij00} k_{ij}` in the adapted frame. -/
def belSecond (z : ChartPoint) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, B.belArray z i.succ j.succ 0 0 * B.kk i j z

/-- The hypotheses for the balance of the Bel current on the whole product. The constants only
have to be finite. -/
structure BalanceData (Λ K : ℝ) : Prop where
  vacuum : B.Vacuum
  maximal : B.Maximal
  compared : Strategy.Provisional.Compared B Λ
  lapse : ∀ z ∈ slab s, B.n z ∈ Icc (1/2:ℝ) 1
  second : ∀ z ∈ slab s, arrayNorm (fun q : Fin 3 × Fin 3 => B.kk q.1 q.2 z) ≤ K

namespace BalanceData
variable {B} (D : B.BalanceData Λ K)
include D

/-- The normal product with complete leaves. -/
def toProduct : NormalProduct Space Space where
  S := s
  pos := B.length
  slab := B.product
  complete t ht := (ComparableCoordinates.complete (B.product.riemannian t ht) D.compared.one_le
    fun x v => D.compared (t,x) ⟨ht,mem_univ _⟩ v).2.2.2.2
  lapse t ht x := ⟨(D.lapse (t,x) ⟨ht,mem_univ _⟩).1,
    (D.lapse (t,x) ⟨ht,mem_univ _⟩).2.trans (by norm_num)⟩
  K := K
  K_nonneg := (arrayNorm_nonneg _).trans (D.second (0,0) ⟨left_mem_Icc.mpr B.length.le,mem_univ _⟩)
  second t ht x := (B.K_eq ht x).trans_le (D.second (t,x) ⟨ht,mem_univ _⟩)

theorem lapse_two : ∀ z ∈ slab s, B.n z ≤ 2 := fun z hz =>
  (D.lapse z hz).2.trans one_le_two

/-- The current is a smooth field of the product. -/
theorem current_smooth : Optical.AngularGeometry.NormalSlab.SmoothVector
    (Time.Domain.closedInterval D.toProduct.pos) B.belCurrent :=
  Optical.Buffer.vector_of_contDiff B.belCurrent_smooth

/-- The spatial frame vectors have Euclidean length at most `√Λ`. -/
theorem frame_norm (hz : z ∈ slab s) (i : Fin 3) : ‖(B.e i.succ z).2‖ ≤ √Λ := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le D.compared.one_le
  refine Real.le_sqrt_of_sq_le ?_
  have h := (D.compared z hz (B.e i.succ z).2).1
  have h₁ : B.g z (B.e i.succ z).2 (B.e i.succ z).2 = 1 :=
    (B.spatial_ortho hz i i).trans (if_pos rfl)
  rwa [h₁,inv_mul_le_iff₀ hΛ,mul_one] at h

/-- The spatial part of the current is controlled by the energy density. -/
theorem current_spatial (hz : z ∈ slab s) :
    ‖(B.belCurrent z).2‖ ≤ 3 * √Λ * B.belArray z 0 0 0 0 := by
  have hq := B.belArray_nonneg D.vacuum D.maximal hz
  have h₀ : (B.e 0 z).2 = 0 := by rw [B.e_zero hz]; rfl
  have he : (B.belCurrent z).2 =
      -∑ i : Fin 3, B.belArray z i.succ 0 0 0 • (B.e i.succ z).2 := by
    rw [belCurrent,Prod.snd_neg,Prod.snd_sum,Fin.sum_univ_succ]
    simp only [Prod.smul_snd,h₀,smul_zero,zero_add]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [show sign i.succ = 1 from if_neg (Fin.succ_ne_zero i),one_mul]
  have hi (i : Fin 3) : |B.belArray z i.succ 0 0 0| ≤ B.belArray z 0 0 0 0 := by
    have h := B.belArray_spatial D.vacuum D.maximal hz (Pi.single i 1)
    have h₁ : arrayNorm (Pi.single i (1:ℝ) : Fin 3 → ℝ) = 1 := by
      rw [arrayNorm,Real.sqrt_eq_one]
      simp [Pi.single_apply]
    rw [h₁,one_mul] at h
    simpa [Pi.single_apply] using h
  rw [he,norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (√Λ * B.belArray z 0 0 0 0) fun i _ => ?_).trans_eq ?_)
  · rw [norm_smul,mul_comm (√Λ)]
    exact mul_le_mul (hi i) (D.frame_norm hz i) (norm_nonneg _) hq
  · simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

/-- The flux density through a face is the length of `R(·,·,·,L)`. -/
theorem current_flux (hz : z ∈ openSlab s) (Q : D.toProduct.OpticalFunction) :
    -B.metric z (B.belCurrent z) (Q.generator z) = 1/4 * ∑ a : Fin 4 × Fin 4 × Fin 4,
      B.four z (B.e a.1 z) (B.e a.2.1 z) (B.e a.2.2 z) (Q.generator z) ^ 2 := by
  have hz' : z ∈ slab s := openSlab_subset s hz
  obtain ⟨-,-,h₁,h₂,-⟩ := Q.null_level hz'
  have hT : B.metric z (B.T z) (B.T z) = -1 := (D.toProduct.T_unit hz'.1).1
  have hN : Q.generator z = B.T z + (Q.generator z - B.T z) := (add_sub_cancel _ _).symm
  have hs (v w : ChartPoint) : B.metric z v w = B.metric z w v := B.metric_symm hz' v w
  have h₂' : B.metric z (B.T z) (Q.generator z) = -1 := neg_eq_iff_eq_neg.mp h₂
  have h₁' : B.metric z (Q.generator z) (Q.generator z) = 0 := h₁
  rw [hN]
  refine B.belCurrent_null D.vacuum D.maximal D.lapse_two hz ?_ ?_
  · rw [map_sub,h₂',hT,sub_self]
  · rw [map_sub,map_sub,sub_apply,sub_apply,h₁',h₂',hT,hs (Q.generator z),h₂']
    norm_num

/-- The divergence of the current away from the caps. -/
theorem current_divergence (hz : z ∈ openSlab s) :
    ‖B.product.currentDivergence B.belCurrent z‖ₑ ≤
      ENNReal.ofReal (3 * len B.aa z * B.belArray z 0 0 0 0) + 3 * ‖B.belSecond z‖ₑ := by
  have hz' : z ∈ slab s := openSlab_subset s hz
  have hq := B.belArray_nonneg D.vacuum D.maximal hz'
  have h₁ : ∑ i : Fin 3, B.belArray z i.succ 0 0 0 *
      fderivWithin ℝ (Real.log ∘ B.n) (slab s) z (B.e i.succ z) =
        ∑ i : Fin 3, B.aa i z * B.belArray z i.succ 0 0 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    exact congrArg (· * _) (B.log_lapse hz' i)
  have h₂ := B.belArray_spatial D.vacuum D.maximal hz' fun i => B.aa i z
  rw [B.belCurrent_divergence D.vacuum D.maximal D.lapse_two hz,h₁]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← ofReal_norm,norm_mul,Real.norm_ofNat,mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  · rw [enorm_mul]
    refine le_of_eq (congrArg (· * _) ?_)
    rw [Real.enorm_eq_ofReal (by norm_num),ENNReal.ofReal_ofNat]

omit D in
private theorem two_square {Y : Type*} [MeasurableSpace Y] (f : Y → ℝ) (μ : Measure Y) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num)
  simpa only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat] using h

/-- The energy of a leaf is an eighth of the square of the curvature norm. -/
theorem energy_leaf {t : ℝ} (ht : t ∈ Icc 0 s) :
    ∫⁻ x, ENNReal.ofReal (B.belArray (t,x) 0 0 0 0) ∂B.leaf t =
      ENNReal.ofReal (1/8) * B.leafSize t 2 B.R ^ 2 := by
  rw [Fields.leafSize,two_square,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have h : 0 ≤ ∑ a, B.R a (t,x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [B.belArray_energy D.vacuum D.maximal ⟨ht,mem_univ _⟩,ENNReal.ofReal_mul (by norm_num),
    Real.enorm_of_nonneg (Real.sqrt_nonneg _),← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt h]

/-- The energy over the slab. -/
theorem energy_volume {m : ℝ} (hm₀ : 0 ≤ m)
    (hm : ∀ t ∈ Icc 0 s, B.leafSize t 2 B.R ≤ ENNReal.ofReal m) :
    ∫⁻ p in slab s, ENNReal.ofReal (B.belArray p 0 0 0 0) ∂D.toProduct.dV ≤
      ENNReal.ofReal (1/8 * m^2 * s) := by
  classical
  have hs : MeasurableSet (slab s) := measurableSet_Icc.prod .univ
  let f := (slab s).indicator fun p => ENNReal.ofReal (B.belArray p 0 0 0 0)
  have hf : Measurable f := by
    rw [show f = (slab s).piecewise (fun p => ENNReal.ofReal (B.belArray p 0 0 0 0)) 0 from
      (piecewise_eq_indicator (s := slab s)).symm]
    exact (ENNReal.continuous_ofReal.comp_continuousOn
      (B.belArray_smooth 0 0 0 0).continuousOn).measurable_piecewise continuousOn_const hs
  rw [← lintegral_indicator hs]
  refine (D.toProduct.lintegral_dV hf).trans_le ?_
  have h (t : ℝ) (ht : t ∈ Icc 0 s) : ∫⁻ x, f (t,x) * ENNReal.ofReal (B.n (t,x))
      ∂sliceVolume B.product t ≤ ENNReal.ofReal (1/8 * m^2) := by
    rw [Strategy.Provisional.sliceVolume_leaf B ht]
    refine (lintegral_mono fun x => ?_).trans ((D.energy_leaf ht).trans_le ?_)
    · have hz : ((t,x) : ChartPoint) ∈ slab s := ⟨ht,mem_univ _⟩
      refine (mul_le_of_le_one_right zero_le
        (ENNReal.ofReal_le_one.mpr (D.lapse _ hz).2)).trans_eq (indicator_of_mem hz _)
    · rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow hm₀]
      gcongr
      exact hm t ht
  refine (setLIntegral_mono' measurableSet_Icc h).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul (by positivity)]

/-- **The energy balance on a region.** The energy of the upper cap and the flux through the face
are bounded by the energy of the lower cap, the acceleration and the contraction
`Q_{ij00}k^{ij}`. -/
theorem region_balance (R : D.toProduct.Region) {a m : ℝ} (ha₀ : 0 ≤ a)
    (ha : ∀ z ∈ slab s, len B.aa z ≤ a) (hm₀ : 0 ≤ m)
    (hm : ∀ t ∈ Icc 0 s, B.leafSize t 2 B.R ≤ ENNReal.ofReal m) :
    (∫⁻ x in R.cap R.s, ENNReal.ofReal (B.belArray (R.s,x) 0 0 0 0) ∂B.leaf R.s) +
      ∫⁻ p, ENNReal.ofReal (1/4 * ∑ a : Fin 4 × Fin 4 × Fin 4, B.four p (B.e a.1 p)
        (B.e a.2.1 p) (B.e a.2.2 p) (R.generator p) ^ 2) ∂R.faceMeasure ≤
    ENNReal.ofReal (1/8) * B.leafSize R.r 2 B.R ^ 2 +
      (ENNReal.ofReal (3*a) * ENNReal.ofReal (1/8 * m^2 * s) +
        3 * ∫⁻ p in slab s, ‖B.belSecond p‖ₑ ∂D.toProduct.dV) := by
  have hs : R.s ∈ Icc 0 s := R.interval_subset (right_mem_Icc.mpr R.lt.le)
  have hr : R.r ∈ Icc 0 s := R.interval_subset (left_mem_Icc.mpr R.lt.le)
  have hD : R.domain ⊆ slab s := fun p hp => ⟨R.interval_subset hp.1,mem_univ _⟩
  have hDm : MeasurableSet R.domain := R.closed.1.measurableSet
  have hq : ∫⁻ p in R.domain, ENNReal.ofReal (B.belArray p 0 0 0 0) ∂D.toProduct.dV ≤
      ENNReal.ofReal (1/8 * m^2 * s) := (lintegral_mono_set hD).trans (D.energy_volume hm₀ hm)
  have he (p : ChartPoint) (hp : p ∈ slab s) :
      -B.metric p (B.belCurrent p) (B.T p) = B.belArray p 0 0 0 0 := B.belCurrent_time hp
  have hface : ∀ᵐ p ∂R.faceMeasure, -B.metric p (B.belCurrent p) (R.generator p) =
      1/4 * ∑ a : Fin 4 × Fin 4 × Fin 4, B.four p (B.e a.1 p) (B.e a.2.1 p) (B.e a.2.2 p)
        (R.generator p) ^ 2 := by
    rcases h : R.level with _ | ⟨Q,c⟩
    · rw [R.faceMeasure_whole h,ae_zero]
      exact Filter.eventually_bot
    · filter_upwards [R.faceMeasure_carrier] with p hp
      have hg : R.generator p = Q.generator p := by
        simp only [ProductSlab.NormalProduct.Region.generator,h]
      rw [hg]
      exact D.current_flux ⟨⟨R.nonneg.trans_lt hp.2.1,hp.2.2.trans_le R.le⟩,mem_univ _⟩ Q
  have h := R.balance D.current_smooth (c := 3*√Λ)
    (fun p hp => (B.belArray_nonneg D.vacuum D.maximal hp).trans_eq (he p hp).symm)
    (fun p hp => (D.current_spatial hp).trans_eq (congrArg (3*√Λ * ·) (he p hp).symm))
    (hface.mono fun p hp => by
      refine le_of_le_of_eq ?_ hp.symm
      positivity)
    ((setLIntegral_congr_fun hDm fun p hp => congrArg ENNReal.ofReal (he p (hD hp))).trans_lt
      (hq.trans_lt ENNReal.ofReal_lt_top)).ne
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 s) (U : Set Space) :
      ∫⁻ x in U, ENNReal.ofReal (-B.metric (t,x) (B.belCurrent (t,x)) (B.T (t,x)))
        ∂sliceVolume B.product t =
      ∫⁻ x in U, ENNReal.ofReal (B.belArray (t,x) 0 0 0 0) ∂B.leaf t := by
    rw [Strategy.Provisional.sliceVolume_leaf B ht]
    exact lintegral_congr fun x => congrArg ENNReal.ofReal (he (t,x) ⟨ht,mem_univ _⟩)
  have h₂ := lintegral_congr_ae (hface.mono fun p hp => congrArg ENNReal.ofReal hp)
  have hae : ∀ᵐ p ∂(D.toProduct.dV.restrict R.domain), p ∈ openSlab s := by
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp D.toProduct.caps_null.2,
      measure_eq_zero_iff_ae_notMem.mp D.toProduct.outside_null.2] with p h₁ h₂
    have hp : p ∈ slab s := not_not.mp h₂
    exact ⟨⟨lt_of_le_of_ne hp.1.1 fun h => h₁ ⟨Or.inl h.symm,mem_univ _⟩,
      lt_of_le_of_ne hp.1.2 fun h => h₁ ⟨Or.inr h,mem_univ _⟩⟩,mem_univ _⟩
  have hdiv : ∫⁻ p in R.domain, ‖B.product.currentDivergence B.belCurrent p‖ₑ
      ∂D.toProduct.dV ≤ ENNReal.ofReal (3*a) * ENNReal.ofReal (1/8 * m^2 * s) +
        3 * ∫⁻ p in slab s, ‖B.belSecond p‖ₑ ∂D.toProduct.dV := by
    have hb : ∀ᵐ p ∂(D.toProduct.dV.restrict R.domain),
        ‖B.product.currentDivergence B.belCurrent p‖ₑ ≤ ENNReal.ofReal (3*a) *
          ENNReal.ofReal (B.belArray p 0 0 0 0) + 3 * ‖B.belSecond p‖ₑ := by
      filter_upwards [hae] with p hp
      have hz := openSlab_subset s hp
      refine (D.current_divergence hp).trans (add_le_add ?_ le_rfl)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha p hz) (by norm_num))
          (B.belArray_nonneg D.vacuum D.maximal hz))
    have hm : AEMeasurable (fun p => ENNReal.ofReal (3*a) *
        ENNReal.ofReal (B.belArray p 0 0 0 0)) (D.toProduct.dV.restrict R.domain) :=
      ((((B.belArray_smooth 0 0 0 0).continuousOn.mono hD).aemeasurable
        hDm).ennreal_ofReal).const_mul _
    refine (lintegral_mono_ae hb).trans ?_
    rw [lintegral_add_left' hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (by norm_num)]
    exact add_le_add (mul_le_mul_right hq _) (mul_le_mul_right (lintegral_mono_set hD) _)
  refine ((congrArg₂ (· + ·) (h₁ _ hs _) h₂).symm.trans_le h).trans (add_le_add ?_ hdiv)
  exact ((h₁ _ hr _).trans_le (setLIntegral_le_lintegral _ _)).trans_eq (D.energy_leaf hr)

end BalanceData
end Curvature.Optical.Lapse.Framed
