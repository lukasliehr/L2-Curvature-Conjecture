import Curvature.Optical.ParallelFrame.RaySup

/-!
# Mixed bounds from the first screen energy

Lemma `st:fm109-2:mixed-magnitudes`. The lapse is only a Borel weight
on the closed slab. The bundle is an arbitrary smooth real metric
bundle with a smooth metric connection. Only the time derivative of the
section enters the ray estimates, so the lapse is never differentiated.
The constant depends only on the comparison of the section metrics.
-/

open Filter MeasureTheory Set Module Bundle FiberBundle Manifold
open scoped ENNReal Bundle ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical

open Sharp (X slab xt)
open Sharp.Frame (slabMeasure densityMeasure)
open Heat.Plane (Comparable)
open RaySup (Base Derivative SmoothSection Pairing strip length initial temporal spatial maximum
  mem_strip)

/-- Smooth comparable section metrics on the closed slab, weighted by a
lapse which is only assumed Borel on the slab. -/
structure WeightedSlab (K s : ℝ) where
  time : s ∈ Ioc 0 1
  P : ℝ → Comparable K
  metric : ContDiffOn ℝ ∞ (fun z : Base => (P z.1).g z.2) (strip s)
  n : Base → ℝ
  borel : Measurable ((strip s).restrict n)
  lapse : ∀ z ∈ strip s, n z ∈ Icc (1/2:ℝ) 1

namespace WeightedSlab

variable {K s : ℝ} (H : WeightedSlab K s) {E : Type*} [NormedAddCommGroup E]

def J (z : Base) := (H.P z.1).ρ z.2
def μ := slabMeasure s H.P
def ν := densityMeasure H.μ H.n

/-- The norm on the section at time `t`, with its own area. -/
def cap (f : Base → E) (t : ℝ) (p : ℝ≥0∞) := eLpNorm (fun x => f (t,x)) p (H.P t).μ

def sections : RaySup.Metric s :=
  ⟨fun z => (H.P z.1).g z.2,H.metric.continuousOn,fun z _ => (H.P z.1).symm z.2,
    fun z _ => (H.P z.1).positive z.2⟩

/-- A constant for all assertions, depending only on the metric comparison. -/
def mixedCost (K : ℝ) := 8 * K^2 * RaySup.cost K

theorem one_le_cost {K : ℝ} (hK : 1 ≤ K) : 1 ≤ RaySup.cost K := by
  have h : (1:ℝ) ≤ 2 ^ (1/4:ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h' : 0 ≤ √12 * K^(1/4:ℝ) := by positivity
  unfold RaySup.cost
  linarith

theorem mixedCost_pos (hK : 1 ≤ K) : 0 < mixedCost K := by
  have := RaySup.cost_pos hK
  unfold mixedCost
  positivity

private theorem rpow_le {a : ℝ} (ha : 1 ≤ a) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    a ^ (1/p.toReal) ≤ a := by
  refine (Real.rpow_le_rpow_of_exponent_le ha ?_).trans_eq (Real.rpow_one a)
  by_cases h : p = ⊤
  · simp [h]
  rw [div_le_one (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' h)]
  simpa using ENNReal.toReal_mono h hp

theorem area_norm (t : ℝ) (f : X → E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f p (H.P t).μ ≤ ENNReal.ofReal K * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ ENNReal.ofReal K * eLpNorm f p (H.P t).μ := by
  have h := Sharp.Frame.leaf_norm (H.P t) f p
  have hc := ENNReal.ofReal_le_ofReal (rpow_le (H.P t).one_le hp)
  exact ⟨h.1.trans (mul_le_mul_left hc _),h.2.trans (mul_le_mul_left hc _)⟩

theorem mem_ae : ∀ᵐ z ∂H.μ, z ∈ strip s :=
  (withDensity_absolutelyContinuous _ _).ae_le (mem_strip s)

theorem bulk_norm (f : Base → E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f p H.ν ≤ ENNReal.ofReal (2*K) * eLpNorm f p (slab s) ∧
      eLpNorm f p (slab s) ≤ ENNReal.ofReal (2*K) * eLpNorm f p H.ν := by
  have hk := (H.P 0).one_le
  have hn : ∀ᵐ z ∂H.μ, (2:ℝ)⁻¹ ≤ H.n z ∧ H.n z ≤ 2 := H.mem_ae.mono fun z hz =>
    ⟨by rw [← one_div]; exact (H.lapse z hz).1,(H.lapse z hz).2.trans one_le_two⟩
  have a := Sharp.Frame.slab_norm (T := s) H.P f p
  have b := Sharp.Frame.norm_bounds (by norm_num : (0:ℝ) < 2) hn f p
  have ha := ENNReal.ofReal_le_ofReal (rpow_le hk hp)
  have hb := ENNReal.ofReal_le_ofReal (rpow_le one_le_two hp)
  rw [ENNReal.ofReal_mul (by norm_num)]
  constructor
  · rw [mul_assoc]
    exact b.1.trans (mul_le_mul' hb (a.1.trans (mul_le_mul_left ha _)))
  · rw [mul_comm (ENNReal.ofReal 2),mul_assoc]
    exact a.2.trans (mul_le_mul' ha (b.2.trans (mul_le_mul_left hb _)))

theorem slab_eq : slab s = volume.restrict (strip s) := by
  rw [slab,Sharp.time,Measure.restrict_prod_eq_prod_univ,strip,Measure.volume_eq_prod]

/-- The weighted measure has the Borel density `n J_t` with respect to `dt dy`. -/
theorem lintegral_ν {f : Base → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂H.ν =
      ∫⁻ t in Icc 0 s, ∫⁻ y, ENNReal.ofReal (H.n (t,y) * H.J (t,y)) * f (t,y) := by
  have hm : MeasurableSet (strip s) := measurableSet_Icc.prod MeasurableSet.univ
  have hj : AEMeasurable (fun z => ENNReal.ofReal (H.J z)) (slab s) := by
    rw [slab_eq]
    exact (ENNReal.continuous_ofReal.comp_continuousOn
      (Sharp.Frame.density_smooth H.P H.metric).continuousOn).aemeasurable hm
  have hn : AEMeasurable (fun z => ENNReal.ofReal (H.n z)) (slab s) := by
    rw [slab_eq]
    exact (aemeasurable_restrict_of_measurable_subtype hm H.borel).ennreal_ofReal
  have hn' : AEMeasurable (fun z => ENNReal.ofReal (H.n z)) H.μ :=
    hn.mono_ac (withDensity_absolutelyContinuous _ _)
  have h := lintegral_withDensity_eq_lintegral_mul₀ hj (hn.mul hf.aemeasurable)
  rw [ν,densityMeasure,lintegral_withDensity_eq_lintegral_mul₀ hn' hf.aemeasurable]
  refine h.trans ?_
  rw [slab,lintegral_prod _ (hj.mul (hn.mul hf.aemeasurable)),Sharp.time]
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  refine lintegral_congr fun y => ?_
  have h : 0 ≤ H.n (t,y) := (by norm_num : (0:ℝ) ≤ 1/2).trans (H.lapse _ ⟨ht,mem_univ _⟩).1
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul h,← mul_assoc,mul_comm (ENNReal.ofReal (H.J _))]

/-- Integrate the ray supremum over the nondegenerate time interval. -/
theorem slab_le_xt (hs : s ∈ Ioc 0 1) {f : Base → ℝ} (hf : ContinuousOn f (strip s))
    {p : ℝ≥0∞} (hp : p ≠ 0) (ht : p ≠ ⊤) : eLpNorm f p (slab s) ≤ xt s p ⊤ f := by
  rw [RaySup.xt_eq hs.1 hf,eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht,slab,
    lintegral_prod_symm _ ((RaySup.measurable hf).enorm.pow_const _)]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
  rw [enorm_eq_self]
  calc
    _ ≤ ∫⁻ _, maximum s f x ^ p.toReal ∂Sharp.time s :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
        ENNReal.rpow_le_rpow (RaySup.maximum_ge ht x f) ENNReal.toReal_nonneg)
    _ ≤ _ := by
      rw [lintegral_const,Sharp.time_mass]
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr hs.2)

theorem cap_le {f : Base → ℝ} (hf : ContinuousOn f (strip s)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {t : ℝ} (ht : t ∈ Icc 0 s) : H.cap f t p ≤ ENNReal.ofReal K * xt s p ⊤ f := by
  refine (H.area_norm t _ hp).1.trans (mul_le_mul_right ?_ _)
  rw [RaySup.xt_eq H.time.1 hf]
  exact eLpNorm_mono_enorm fun x => (RaySup.maximum_ge ht x f).trans_eq (enorm_eq_self _).symm

theorem bulk_le {f : Base → ℝ} (hf : ContinuousOn f (strip s)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : p ≠ ⊤) : eLpNorm f p H.ν ≤ ENNReal.ofReal (2*K) * xt s p ⊤ f :=
  (H.bulk_norm f hp).1.trans
    (mul_le_mul_right (slab_le_xt H.time hf (zero_lt_one.trans_le hp).ne' h) _)

variable {V : Base → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
    {F : ∀ z, V z} {D : Derivative V}

/-- The length of `n⁻¹ ∇_t F`, with the lapse used pointwise. -/
def temporalL (D : Derivative V) (z : Base) := ‖(H.n z)⁻¹ • D z (1,0)‖

theorem temporal_le {z : Base} (hz : z ∈ strip s) : temporal D z ≤ H.temporalL D z := by
  have h := H.lapse z hz
  have hp : 0 < H.n z := (by norm_num : (0:ℝ) < 1/2).trans_le h.1
  rw [temporalL,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hp).mpr h.2)

theorem temporal_norm : eLpNorm (temporal D) 2 (slab s) ≤
    ENNReal.ofReal (2*K) * eLpNorm (H.temporalL D) 2 H.ν := by
  refine (eLpNorm_mono_ae ((mem_strip s).mono fun z hz => ?_)).trans
    (H.bulk_norm (H.temporalL D) one_le_two).2
  rw [Real.norm_of_nonneg (show 0 ≤ temporal D z from norm_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ H.temporalL D z from norm_nonneg _)]
  exact H.temporal_le hz

/-- The two ray estimates and the consequences for the caps and the bulk.
Each mixed norm is by `RaySup.xt_eq` the norm of the literal supremum on
the closed ray. -/
structure Bounds (H : WeightedSlab K s) (F : ∀ z, V z) (D : Derivative V) (C : ℝ) : Prop where
  two : xt s 2 ⊤ (length F) ^ 2 ≤ ENNReal.ofReal C *
    (H.cap (length F) 0 2 ^ 2 + eLpNorm (length F) 2 H.ν * eLpNorm (H.temporalL D) 2 H.ν)
  four : H.cap (length F) 0 4 < ⊤ → eLpNorm (length F) 2 H.ν < ⊤ →
    eLpNorm (spatial H.sections D) 2 H.ν < ⊤ → eLpNorm (H.temporalL D) 2 H.ν < ⊤ →
    xt s 4 ⊤ (length F) ≤ ENNReal.ofReal C * (H.cap (length F) 0 4 +
      eLpNorm (spatial H.sections D) 2 H.ν ^ (1/2:ℝ) * eLpNorm (H.temporalL D) 2 H.ν ^ (1/2:ℝ))
  caps : ∀ p ∈ ({2,4} : Set ℝ≥0∞),
    (⨆ t ∈ Icc 0 s, H.cap (length F) t p) ≤ ENNReal.ofReal C * xt s p ⊤ (length F)
  bulk : ∀ p ∈ ({2,4} : Set ℝ≥0∞),
    eLpNorm (length F) p H.ν ≤ ENNReal.ofReal C * xt s p ⊤ (length F)

theorem cost_le {K : ℝ} (hK : 1 ≤ K) : 2*K ≤ mixedCost K ∧ 2*(2*K)^2 ≤ mixedCost K ∧
    RaySup.cost K * (2*K) ≤ mixedCost K := by
  have h := one_le_cost hK
  have hk : K ≤ K^2 := by nlinarith
  have hp : 0 ≤ RaySup.cost K := zero_le_one.trans h
  have h₁ : 8*K^2 ≤ mixedCost K := le_mul_of_one_le_right (by positivity) h
  refine ⟨by nlinarith,by nlinarith,?_⟩
  unfold mixedCost
  nlinarith [mul_le_mul_of_nonneg_right hk hp,mul_nonneg (sq_nonneg K) hp]

theorem bounds (d : Pairing s F D) : H.Bounds F D (mixedCost K) := by
  have hK := (H.P 0).one_le
  obtain ⟨c₁,c₂,c₃⟩ := cost_le hK
  have hc : ContinuousOn (length F) (strip s) := d.continuous
  have b := d.bounds H.time.1
  let c := ENNReal.ofReal (2*K)
  have hKc : ENNReal.ofReal K ≤ c := ENNReal.ofReal_le_ofReal (by linarith)
  have hi (p : ℝ≥0∞) (hp : 1 ≤ p) :
      eLpNorm (initial (length F)) p volume ≤ c * H.cap (length F) 0 p :=
    (H.area_norm 0 _ hp).2.trans (mul_le_mul_left hKc _)
  have hf : eLpNorm (length F) 2 (slab s) ≤ c * eLpNorm (length F) 2 H.ν :=
    (H.bulk_norm _ one_le_two).2
  have hg : eLpNorm (temporal D) 2 (slab s) ≤ c * eLpNorm (H.temporalL D) 2 H.ν := H.temporal_norm
  have ha : eLpNorm (spatial H.sections D) 2 (slab s) ≤
      c * eLpNorm (spatial H.sections D) 2 H.ν := (H.bulk_norm _ one_le_two).2
  have hone (p : ℝ≥0∞) (hp : p ∈ ({2,4} : Set ℝ≥0∞)) : 1 ≤ p ∧ p ≠ ⊤ := by
    rcases hp with rfl|rfl
    · exact ⟨one_le_two,by norm_num⟩
    · exact ⟨by norm_num,by norm_num⟩
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ (c * H.cap (length F) 0 2)^2 + 2 * (c * eLpNorm (H.temporalL D) 2 H.ν) *
          (c * eLpNorm (length F) 2 H.ν) :=
        b.squared.trans (add_le_add (pow_le_pow_left' (hi 2 one_le_two) 2)
          (mul_le_mul' (mul_le_mul_right hg 2) hf))
      _ ≤ 2 * c^2 * (H.cap (length F) 0 2 ^ 2 +
          eLpNorm (length F) 2 H.ν * eLpNorm (H.temporalL D) 2 H.ν) := by
        rw [mul_add]
        refine add_le_add ?_ (le_of_eq (by ring))
        rw [mul_pow,mul_assoc]
        exact le_mul_of_one_le_left' one_le_two
      _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        rw [show 2 * c^2 = ENNReal.ofReal (2 * (2*K)^2) by
          rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_ofNat]]
        exact ENNReal.ofReal_le_ofReal c₂
  · intro h₀ h₁ h₂ h₃
    have hlt {x y : ℝ≥0∞} (h : x ≤ c * y) (hy : y < ⊤) : x < ⊤ :=
      h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy)
    have h := b.four K hK H.sections (fun z _ v => ((H.P z.1).bounds z.2 v).2)
      (hlt (hi 4 (by norm_num)) h₀) (hlt hf h₁) (hlt hg h₃) (hlt ha h₂)
    refine h.trans ((mul_le_mul_right (add_le_add (hi 4 (by norm_num))
      (mul_le_mul' (ENNReal.rpow_le_rpow hg (by norm_num : (0:ℝ) ≤ 1/2))
        (ENNReal.rpow_le_rpow ha (by norm_num : (0:ℝ) ≤ 1/2)))) _).trans ?_)
    have hcc : c^(1/2:ℝ) * c^(1/2:ℝ) = c := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    calc
      _ = ENNReal.ofReal (RaySup.cost K) * (c * H.cap (length F) 0 4 +
          (c^(1/2:ℝ) * c^(1/2:ℝ)) * (eLpNorm (spatial H.sections D) 2 H.ν ^ (1/2:ℝ) *
            eLpNorm (H.temporalL D) 2 H.ν ^ (1/2:ℝ))) := by ring
      _ = ENNReal.ofReal (RaySup.cost K * (2*K)) * (H.cap (length F) 0 4 +
          eLpNorm (spatial H.sections D) 2 H.ν ^ (1/2:ℝ) *
            eLpNorm (H.temporalL D) 2 H.ν ^ (1/2:ℝ)) := by
        rw [hcc,← mul_add,← mul_assoc,ENNReal.ofReal_mul (RaySup.cost_pos hK).le]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal c₃) _
  · intro p hp
    refine iSup₂_le fun t ht => (H.cap_le hc (hone p hp).1 ht).trans (mul_le_mul_left ?_ _)
    exact hKc.trans (ENNReal.ofReal_le_ofReal c₁)
  · intro p hp
    exact (H.bulk_le hc (hone p hp).1 (hone p hp).2).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal c₁) _)

local notation "I" => 𝓘(ℝ,Base)
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace (TotalSpace W V)] [FiberBundle W V] [VectorBundle ℝ W V]
    [ContMDiffVectorBundle ∞ W V I] [IsContMDiffRiemannianBundle I ∞ W V]

/-- The bounds for a smooth section, including at the caps, of any smooth real
metric bundle of finite rank with a smooth metric connection. -/
theorem mixed_magnitudes (h : SmoothSection s W F D) : H.Bounds F D (mixedCost K) :=
  H.bounds (h.pairing H.time.1)

end WeightedSlab
end Curvature.Optical
