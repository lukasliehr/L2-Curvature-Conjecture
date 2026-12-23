import Curvature.Optical.FixedFace.Traces.Primitive
import Curvature.Optical.FixedFace.Traces.Rays
import Curvature.Fourier.Background.MixedIntegral
import Curvature.Sharp.Setting

/-!
# Incoming lapse increments from the corrected transport

Lemma `st:fd109-3:lapse-traces`. On almost every ray the primitive `W` is
absolutely continuous with derivative `G`, so the smooth factor `b` moves
across the derivative and only `∂_t b` and the two end values of `W` appear.
Minkowski in time, the plane embeddings and Hölder bound the increments
between almost all pairs of times. Fatou's lemma gives every time, with the caps.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X time slab openSlab tx xt)
open Sharp.PlaneSobolev (half_range)
open RaySup (Base strip maximum dt)
open Fourier (sectionSize sectionSize_le mixedSize)

section Norms

variable {s : ℝ} {f g : Base → ℝ}

/-- The time interval has mass at most one. -/
theorem time_exponent (hs : s ∈ Ioc 0 1) {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ (time s)) :
    ∫⁻ t, φ t ∂time s ≤ eLpNorm φ 2 (time s) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
    hφ.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  refine h.trans (mul_le_of_le_one_right' (ENNReal.rpow_le_one (Sharp.time_range hs).2 ?_))
  norm_num

/-- Hölder on the sections and in time. -/
theorem tx_product (hf : AEStronglyMeasurable f (slab s)) (hg : AEStronglyMeasurable g (slab s)) :
    tx s 1 4 (fun z => f z * g z) ≤ tx s 2 8 f * tx s 2 8 g := by
  have mf := sections_measurable hf 8
  have mg := sections_measurable hg 8
  have hh : ∀ᵐ t ∂time s, eLpNorm (fun x => f (t,x) * g (t,x)) 4 volume ≤
      eLpNorm (fun x => f (t,x)) 8 volume * eLpNorm (fun x => g (t,x)) 8 volume := by
    letI : ENNReal.HolderTriple 8 8 4 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    filter_upwards [hf.prodMk_left,hg.prodMk_left] with t h₁ h₂
    have he := eLpNorm_smul_le_mul_eLpNorm (p := 8) (q := 8) (r := 4) h₂ h₁
    exact he
  have hc : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (time s) hc mf mg
  unfold tx
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [enorm_eq_self,ENNReal.toReal_ofNat]
  exact (lintegral_mono_ae hh).trans h

/-- Integrate the magnitudes on the rays before or after the plane norm. -/
theorem ray_minkowski (hf : AEStronglyMeasurable f (slab s)) :
    eLpNorm (fun y => ∫⁻ r, ‖f (r,y)‖ₑ ∂time s) 4 volume ≤ tx s 1 4 f := by
  have h := sectionSize_le (μ := (volume : Measure X)) (ν := time s) (p := 4) (by norm_num)
    (by norm_num) (G := f ∘ Prod.swap) hf.prod_swap
  refine h.trans_eq ?_
  unfold mixedSize tx
  rw [eLpNorm_one_eq_lintegral_enorm]
  refine lintegral_congr fun t => ?_
  rw [enorm_eq_self,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  rfl

theorem tx_one (f : Base → ℝ) (p : ℝ≥0∞) :
    tx s 1 p f = ∫⁻ t, eLpNorm (fun y => f (t,y)) p volume ∂time s := by
  rw [tx,eLpNorm_one_eq_lintegral_enorm]
  rfl

theorem time_combination {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {φ φ₁ φ₂ φ₃ : Y → ℝ≥0∞}
    (h₁ : AEMeasurable φ₁ μ) (h₂ : AEMeasurable φ₂ μ) (h₃ : AEMeasurable φ₃ μ) {k l : ℝ≥0∞}
    (h : ∀ᵐ t ∂μ, φ t ≤ φ₁ t + k * φ₂ t + l * φ₃ t) :
    ∫⁻ t, φ t ∂μ ≤ ∫⁻ t, φ₁ t ∂μ + k * ∫⁻ t, φ₂ t ∂μ + l * ∫⁻ t, φ₃ t ∂μ := by
  refine (lintegral_mono_ae h).trans_eq ?_
  rw [lintegral_add_left' (f := fun t => φ₁ t + k * φ₂ t) (h₁.add (h₂.const_mul k)),
    lintegral_add_left' h₁,lintegral_const_mul'' k h₂,lintegral_const_mul'' l h₃]

theorem scaled_norm {e : X → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (p : ℝ≥0∞) :
    eLpNorm (fun y => κ*|e y|) p volume ≤ ENNReal.ofReal κ * eLpNorm e p volume := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) p
  rw [norm_mul,Real.norm_of_nonneg hκ,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]

theorem add_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {A B : ℝ≥0∞} (h : eLpNorm f p μ ≤ A) (h' : eLpNorm g p μ ≤ B) :
    eLpNorm (fun y => f y + g y) p μ ≤ A + B :=
  (eLpNorm_add_le hf hg hp).trans (add_le_add h h')

theorem plane_triangle {f g e : X → ℝ} (hf : AEStronglyMeasurable f volume)
    (he : AEStronglyMeasurable e volume) (hg : AEStronglyMeasurable g volume) {κ : ℝ} (hκ : 0 ≤ κ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun y => |f y| + κ*|e y| + 2*|g y|) p volume ≤ eLpNorm f p volume +
      ENNReal.ofReal κ * eLpNorm e p volume + ENNReal.ofReal 2 * eLpNorm g p volume := by
  have m₁ : AEStronglyMeasurable (fun y => |f y|) volume := hf.norm
  have m₂ : AEStronglyMeasurable (fun y => κ*|e y|) volume := he.norm.const_mul _
  have m₃ : AEStronglyMeasurable (fun y => 2*|g y|) volume := hg.norm.const_mul _
  have b₁ : eLpNorm (fun y => |f y|) p volume ≤ eLpNorm f p volume := (eLpNorm_norm f).le
  exact add_bound (m₁.add m₂) m₃ hp (add_bound m₁ m₂ hp b₁ (scaled_norm hκ p))
    (scaled_norm (by norm_num) p)

end Norms

/-- The coefficient in the bound for every section. -/
def fourCost (K A : ℝ) := (4*K + 1 + 2*K*Sharp.PlaneSobolev.C (1/2))*A + 8*√8*A^2

variable {K s A : ℝ} {u b h F : Base → ℝ}

/-- The hypotheses on the smooth functions. -/
structure Transport (K s : ℝ) (u b h F : Base → ℝ) : Prop where
  duration : s ∈ Ioc 0 1
  smooth_u : ContDiffOn ℝ ∞ u (strip s)
  smooth_b : ContDiffOn ℝ ∞ b (strip s)
  smooth_h : ContDiffOn ℝ ∞ h (strip s)
  smooth_F : ContDiffOn ℝ ∞ F (strip s)
  bound : ∀ z ∈ strip s, |b z| ≤ K
  equation : ∀ z ∈ strip s, dt s u z = -2*b z*h z + F z

namespace Transport

variable (T : Transport K s u b h F)
include T

theorem nonneg : 0 ≤ K :=
  (abs_nonneg _).trans (T.bound (0,0) ⟨left_mem_Icc.mpr T.duration.1.le,mem_univ _⟩)

theorem dt_continuous {f : Base → ℝ} (hf : ContDiffOn ℝ ∞ f (strip s)) :
    ContinuousOn (dt s f) (strip s) := by
  have hd : UniqueDiffOn ℝ (strip s) :=
    (uniqueDiffOn_Icc T.duration.1).prod uniqueDiffOn_univ
  refine ((hf.continuousOn_fderivWithin hd (by simp)).clm_apply
    (continuousOn_const (c := ((1,0) : Base)))).congr fun z hz => ?_
  exact (ClosedData.time_derivative (a := 0) (c := s)
    (hf.differentiableOn (by simp) z hz)).derivWithin (uniqueDiffOn_Icc T.duration.1 _ hz.1)

/-- The rate of the smooth function in the square norm of the slab. -/
theorem rate_two (D : Primitive s h) (hD : D.size < ⊤) : eLpNorm (dt s u) 2 (slab s) ≤
    eLpNorm F 2 (slab s) + ENNReal.ofReal (2*K) *
      (eLpNorm D.G 2 (slab s) + eLpNorm D.error 2 (time s)) := by
  have hk := T.nonneg
  have hs := D.finite hD
  have hE := D.half.mem hs.2.2.2
  have hG : MemLp D.G 2 (slab s) := ⟨D.measurable,hs.2.1⟩
  have hh := D.split_ae ((T.smooth_h.continuousOn.mono
    (prod_mono Ioo_subset_Icc_self Subset.rfl)).locallyIntegrableOn
      (openSlab s).isOpen.measurableSet) hG hE
  have mF := RaySup.measurable T.smooth_F.continuousOn
  have h₁ : eLpNorm (dt s u) 2 (slab s) ≤
      eLpNorm F 2 (slab s) + ENNReal.ofReal (2*K) * eLpNorm (D.G + D.E) 2 (slab s) := by
    have hb : eLpNorm (dt s u - F) 2 (slab s) ≤
        ENNReal.ofReal (2*K) * eLpNorm (D.G + D.E) 2 (slab s) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
      filter_upwards [RaySup.mem_strip s,hh] with z hz he
      rw [Pi.sub_apply,T.equation z hz,add_sub_cancel_right,he,Pi.add_apply,norm_mul,norm_mul,
        Real.norm_eq_abs (b z)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_neg,Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (T.bound z hz) (by norm_num)
    have mu := RaySup.measurable (T.dt_continuous T.smooth_u)
    calc
      _ = eLpNorm (F + (dt s u - F)) 2 (slab s) := by rw [add_sub_cancel]
      _ ≤ _ := (eLpNorm_add_le mF (mu.sub mF) one_le_two).trans (add_le_add le_rfl hb)
  refine h₁.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
  exact (eLpNorm_add_le hG.1 hE.1 one_le_two).trans (add_le_add le_rfl D.half.two)

/-- The quadratic bound for the maximal increment on the closed rays. -/
theorem maximal : eLpNorm (maximum s fun z => u z - u (0,z.2)) 2 volume ≤
    eLpNorm (dt s u) 2 (slab s) := by
  have hc := T.dt_continuous T.smooth_u
  have hm := RaySup.measurable hc
  rw [← Sharp.xt_two hm]
  refine eLpNorm_mono_enorm fun y => ?_
  rw [enorm_eq_self,enorm_eq_self]
  have hr : ContDiffOn ℝ 1 (fun r => u (r,y)) (Icc 0 s) :=
    RaySup.ray_deriv (T.smooth_u.of_le (by simp)) y
  have hy : AEMeasurable (fun r => ‖dt s u (r,y)‖ₑ) (time s) :=
    ((RaySup.ray hc y).aestronglyMeasurable measurableSet_Icc).enorm
  refine (iSup₂_le fun t ht => ?_).trans ((time_exponent T.duration hy).trans_eq ?_)
  · have he := ray_ftc hr T.duration.1 (left_mem_Icc.mpr T.duration.1.le) ht ht.1
    dsimp only
    rw [← he,intervalIntegral.integral_of_le ht.1]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono' ?_ le_rfl)
    exact Measure.restrict_mono_set _ fun r hr => ⟨hr.1.le,hr.2.trans ht.2⟩
  · exact eLpNorm_enorm _

/-- The magnitude which dominates the rate after moving the factor `b`. -/
def bulk (K s : ℝ) (b F E W : Base → ℝ) (z : Base) : ℝ :=
  |F z| + 2*K*|E z| + 2*|dt s b z * W z|

theorem bulk_measurable (D : Primitive s h) :
    AEStronglyMeasurable (bulk K s b F D.E D.W) (slab s) := by
  have hb := RaySup.measurable (T.dt_continuous T.smooth_b)
  have hF := RaySup.measurable T.smooth_F.continuousOn
  have hE := D.half.joint
  have hW := D.sections.joint
  unfold bulk
  fun_prop

/-- Increments on almost every ray, for all pairs of times on that ray. -/
theorem increments (D : Primitive s h) (hD : D.size < ⊤) :
    ∃ Z : Base → ℝ, (∀ᵐ t ∂time s, (fun y => D.W (t,y)) =ᵐ[volume] fun y => Z (t,y)) ∧
      ∀ᵐ y ∂volume, ∀ a ∈ Icc 0 s, ∀ t ∈ Icc 0 s, a ≤ t →
        ‖u (t,y) - u (a,y)‖ₑ ≤ (∫⁻ r, ‖bulk K s b F D.E D.W (r,y)‖ₑ ∂time s) +
          ENNReal.ofReal (2*K) * ‖Z (t,y)‖ₑ + ENNReal.ofReal (2*K) * ‖Z (a,y)‖ₑ := by
  have hs := T.duration
  have hk := T.nonneg
  have hf := D.finite hD
  have hE := D.half.mem hf.2.2.2
  have hG : MemLp D.G 2 (slab s) := ⟨D.measurable,hf.2.1⟩
  have hW := D.sections.mem hf.1
  let G := hG.1.mk D.G
  have hg : StronglyMeasurable G := hG.1.stronglyMeasurable_mk
  have he : D.G =ᵐ[slab s] G := hG.1.ae_eq_mk
  have hG' : MemLp G 2 (slab s) := hG.ae_eq he
  have hw : Sobolev.HasWeakDeriv volume (openSlab s) [(1,0)] D.W G :=
    D.transport.congr EventuallyEq.rfl (by rwa [← Sharp.slab_open])
  have hfin {f : Base → ℝ} (hf : MemLp f 2 (slab s)) :
      ∀ᵐ y ∂volume, IntegrableOn (fun r => f (r,y)) (Icc 0 s) := by
    have hm := hf.1.stronglyMeasurable_mk
    have hh := hf.1.ae_eq_mk
    have hx : eLpNorm (fun y => eLpNorm (fun r => hf.1.mk f (r,y)) 2 (time s)) 2 volume < ⊤ := by
      have := Sharp.xt_two (T := s) hm.aestronglyMeasurable
      rw [Sharp.xt] at this
      rw [this,← eLpNorm_congr_ae hh]
      exact hf.2
    filter_upwards [Sharp.inner_finite one_le_two (Sharp.measurable_xt s hm 2) hx,
      Sharp.ae_rays hh] with y hy he
    have hi : MemLp (fun r => hf.1.mk f (r,y)) 2 (time s) :=
      ⟨(hm.comp_measurable measurable_prodMk_right).aestronglyMeasurable,hy⟩
    exact (hi.integrable one_le_two).congr he.symm
  have hmaj : ∀ᵐ y ∂volume, Sharp.majorant s G y < ⊤ :=
    (hfin hG').mono fun y hy => hasFiniteIntegral_iff_enorm.mp hy.2
  obtain ⟨w,hZ⟩ := joint_representation hs.1 hW hG' hg hw hmaj
  refine ⟨fun z => w z.2 + Sharp.primitive s G z,Measure.ae_ae_eq_curry_of_prod hZ,?_⟩
  have hh := D.split_ae ((T.smooth_h.continuousOn.mono
    (prod_mono Ioo_subset_Icc_self Subset.rfl)).locallyIntegrableOn
      (openSlab s).isOpen.measurableSet) hG hE
  have hr : ∀ᵐ y ∂volume, ∀ᵐ r ∂time s, h (r,y) = D.G (r,y) + D.E (r,y) :=
    Sharp.ae_rays (T := s) (f := h) (g := D.G + D.E) hh
  filter_upwards [hr,Sharp.ae_rays he,Sharp.ae_rays hZ,hfin hG',hfin hE,hmaj]
    with y h₁ h₂ h₃ h₄ h₅ h₆
  intro a ha t ht hat
  have hp (r : ℝ) (hr : r ∈ Icc 0 s) :
      w y + Sharp.primitive s G (r,y) = primitive (w y) (fun q => G (q,y)) r := by
    rw [Sharp.primitive_eq_volume hr h₆,primitive,intervalIntegral.integral_of_le hr.1,
      integral_Icc_eq_integral_Ioc]
  have hin := ray_increment (K := K) (μ := fun r => u (r,y)) (β := fun r => b (r,y))
    (f := fun r => F (r,y)) (g := fun r => G (r,y)) (e := fun r => D.E (r,y)) hs.1
    (RaySup.ray_deriv (T.smooth_u.of_le (by simp)) y)
    (RaySup.ray_deriv (T.smooth_b.of_le (by simp)) y) (RaySup.ray T.smooth_F.continuousOn y)
    h₄ h₅ (fun r hr => T.bound (r,y) ⟨hr,mem_univ _⟩) (by
      filter_upwards [h₁,h₂,ae_restrict_mem measurableSet_Icc] with r e₁ e₂ hr
      have := T.equation (r,y) ⟨hr,mem_univ _⟩
      rw [e₁,e₂] at this
      exact this) (w y) ha ht hat
  rw [hp t ht,hp a ha,Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal hin).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)) ?_))
  · refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans_eq
      (lintegral_congr_ae ?_))
    filter_upwards [h₃,ae_restrict_mem measurableSet_Icc] with r e₃ hr
    have e₃' : D.W (r,y) = primitive (w y) (fun q => G (q,y)) r := e₃.trans (hp r hr)
    rw [bulk,e₃']
    rfl
  · rw [ENNReal.ofReal_mul (by positivity),Real.enorm_eq_ofReal_abs]
  · rw [ENNReal.ofReal_mul (by positivity),Real.enorm_eq_ofReal_abs]

/-- The plane norms of the dominating magnitude, integrated in time. -/
theorem bulk_four (D : Primitive s h) :
    tx s 1 4 (bulk K s b F D.E D.W) ≤ tx s 1 4 F + ENNReal.ofReal (2*K) * tx s 2 4 D.E +
      ENNReal.ofReal 2 * (tx s 2 8 (dt s b) * tx s 2 8 D.W) := by
  have hk := T.nonneg
  have hb := RaySup.measurable (T.dt_continuous T.smooth_b)
  have hF := RaySup.measurable T.smooth_F.continuousOn
  have hE := D.half.joint
  have hW := D.sections.joint
  have hP : AEStronglyMeasurable (fun z => dt s b z * D.W z) (slab s) := hb.mul hW
  have mE := sections_measurable hE 4
  have hpt : ∀ᵐ t ∂time s, eLpNorm (fun y => bulk K s b F D.E D.W (t,y)) 4 volume ≤
      eLpNorm (fun y => F (t,y)) 4 volume +
        ENNReal.ofReal (2*K) * eLpNorm (fun y => D.E (t,y)) 4 volume +
      ENNReal.ofReal 2 * eLpNorm (fun y => dt s b (t,y) * D.W (t,y)) 4 volume := by
    filter_upwards [hF.prodMk_left,hE.prodMk_left,hP.prodMk_left] with t h₁ h₂ h₃
    exact plane_triangle h₁ h₂ h₃ (by positivity) (by norm_num)
  have h := time_combination (sections_measurable hF 4) mE (sections_measurable hP 4) hpt
  rw [← tx_one,← tx_one,← tx_one (fun z => dt s b z * D.W z)] at h
  exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right (time_exponent T.duration mE) _))
    (mul_le_mul_right (tx_product hb hW) _))

/-- The increments between almost all pairs of times. -/
theorem pairs (D : Primitive s h) (hD : D.size < ⊤) : ∃ P : ℝ → Prop, (∀ᵐ t ∂time s, P t) ∧
    ∀ a ∈ Icc 0 s, ∀ t ∈ Icc 0 s, P a → P t → a ≤ t →
      eLpNorm (fun y => u (t,y) - u (a,y)) 4 volume ≤ tx s 1 4 (bulk K s b F D.E D.W) +
        ENNReal.ofReal (2*K) * tx s ⊤ 4 D.W + ENNReal.ofReal (2*K) * tx s ⊤ 4 D.W := by
  obtain ⟨Z,hZ,hi⟩ := T.increments D hD
  have hm := T.bulk_measurable D
  refine ⟨fun t => (fun y => D.W (t,y)) =ᵐ[volume] (fun y => Z (t,y)) ∧
    AEStronglyMeasurable (fun y => D.W (t,y)) volume ∧
      eLpNorm (fun y => D.W (t,y)) 4 volume ≤ tx s ⊤ 4 D.W,?_,?_⟩
  · have he : ∀ᵐ t ∂time s, eLpNorm (fun y => D.W (t,y)) 4 volume ≤ tx s ⊤ 4 D.W := by
      rw [tx,eLpNorm_exponent_top]
      exact (enorm_ae_le_eLpNormEssSup _ _).mono fun t ht => (enorm_eq_self _).symm.trans_le ht
    filter_upwards [hZ,D.sections.joint.prodMk_left,he] with t h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  rintro a ha t ht ⟨a₁,a₂,a₃⟩ ⟨t₁,t₂,t₃⟩ hat
  let k := ENNReal.ofReal (2*K)
  let I (y : X) := ∫⁻ r, ‖bulk K s b F D.E D.W (r,y)‖ₑ ∂time s
  have mI : AEMeasurable I volume := hm.enorm.lintegral_prod_left'
  have mz {r : ℝ} (h₁ : (fun y => D.W (r,y)) =ᵐ[volume] fun y => Z (r,y))
      (h₂ : AEStronglyMeasurable (fun y => D.W (r,y)) volume) :
      AEMeasurable (fun y => k * ‖Z (r,y)‖ₑ) volume := (h₂.congr h₁).enorm.const_mul k
  have hz {r : ℝ} (h₁ : (fun y => D.W (r,y)) =ᵐ[volume] fun y => Z (r,y))
      (h₂ : AEStronglyMeasurable (fun y => D.W (r,y)) volume)
      (h₃ : eLpNorm (fun y => D.W (r,y)) 4 volume ≤ tx s ⊤ 4 D.W) :
      eLpNorm (fun y => k * ‖Z (r,y)‖ₑ) 4 volume ≤ k * tx s ⊤ 4 D.W := by
    refine le_trans ?_ (mul_le_mul_right h₃ _)
    rw [eLpNorm_congr_ae h₁]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 4 (h₂.congr h₁) (.of_forall fun y => ?_)
    rw [enorm_eq_self]
  have hp : eLpNorm (fun y => u (t,y) - u (a,y)) 4 volume ≤
      eLpNorm (I + (fun y => k * ‖Z (t,y)‖ₑ) + fun y => k * ‖Z (a,y)‖ₑ) 4 volume := by
    refine eLpNorm_mono_enorm_ae (hi.mono fun y hy => ?_)
    rw [enorm_eq_self]
    exact hy a ha t ht hat
  have h₄ : (1:ℝ≥0∞) ≤ 4 := by norm_num
  refine hp.trans ((eLpNorm_add_le (mI.add (mz t₁ t₂)).aestronglyMeasurable
    (mz a₁ a₂).aestronglyMeasurable h₄).trans (add_le_add ((eLpNorm_add_le mI.aestronglyMeasurable
      (mz t₁ t₂).aestronglyMeasurable h₄).trans (add_le_add (ray_minkowski hm) (hz t₁ t₂ t₃)))
        (hz a₁ a₂ a₃)))

end Transport

/-- Points with an almost sure property in every open time interval. -/
theorem good_time {P : ℝ → Prop} (h : ∀ᵐ t ∂time s, P t) {a c : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hc : c ≤ s) : ∃ t ∈ Ioo a c, P t := by
  by_contra! hn
  have hz : volume (Ioo a c) = 0 := measure_mono_null (fun t ht => by
    exact fun hp => hn t ht (hp ⟨ha.trans ht.1.le,ht.2.le.trans hc⟩))
    (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp h))
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
  linarith

/-- A bound between almost all pairs of times holds from the initial cap to every time. -/
theorem limit_bound (hs : 0 < s) (hu : ContinuousOn u (strip s)) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂time s, P t) {B : ℝ≥0∞} {p : ℝ≥0∞}
    (h : ∀ a ∈ Icc 0 s, ∀ t ∈ Icc 0 s, P a → P t → a ≤ t →
      eLpNorm (fun y => u (t,y) - u (a,y)) p volume ≤ B) {t : ℝ} (ht : t ∈ Icc 0 s) :
    eLpNorm (fun y => u (t,y) - u (0,y)) p volume ≤ B := by
  rcases ht.1.eq_or_lt with rfl|h₀
  · simp
  have hn (n : ℕ) : 0 < t/(n+2:ℝ) ∧ t/(n+2:ℝ) ≤ t - t/(n+2:ℝ) ∧ t/(n+2:ℝ) ≤ s := by
    have h₂ : t/(n+2:ℝ) ≤ t/2 := div_le_div_of_nonneg_left h₀.le (by norm_num) (by simp)
    exact ⟨by positivity,by linarith,by linarith [ht.2]⟩
  have ha (n : ℕ) := good_time hP le_rfl (hn n).1 (hn n).2.2
  have hb (n : ℕ) := good_time hP ((hn n).1.le.trans (hn n).2.1)
    (sub_lt_self t (hn n).1) ht.2
  choose a ha₁ ha₂ using ha
  choose c hc₁ hc₂ using hb
  have ma (n : ℕ) : a n ∈ Icc 0 s := ⟨(ha₁ n).1.le,(ha₁ n).2.le.trans (hn n).2.2⟩
  have mc (n : ℕ) : c n ∈ Icc 0 s :=
    ⟨((hn n).1.le.trans (hn n).2.1).trans (hc₁ n).1.le,(hc₁ n).2.le.trans ht.2⟩
  have hz : Tendsto (fun n : ℕ => t/(n+2:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have la : Tendsto a atTop (𝓝 0) :=
    squeeze_zero (fun n => (ha₁ n).1.le) (fun n => (ha₁ n).2.le) hz
  have lc : Tendsto c atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hz)
      tendsto_const_nhds (fun n => (hc₁ n).1.le) (fun n => (hc₁ n).2.le)
  have hl (y : X) : Tendsto (fun n => u (c n,y) - u (a n,y)) atTop (𝓝 (u (t,y) - u (0,y))) := by
    have hr := RaySup.ray hu y
    exact ((hr t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lc,.of_forall mc⟩)).sub
      ((hr 0 (left_mem_Icc.mpr hs.le)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨la,.of_forall ma⟩))
  have hm (n : ℕ) : AEStronglyMeasurable (fun y => u (c n,y) - u (a n,y)) volume :=
    ((RaySup.slice hu (mc n)).sub (RaySup.slice hu (ma n))).aestronglyMeasurable
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ (.of_forall hl)).trans
    ((liminf_le_liminf (.of_forall fun n => ?_)).trans_eq (liminf_const _))
  exact h _ (ma n) _ (mc n) (ha₂ n) (hc₂ n)
    (((ha₁ n).2.le.trans (hn n).2.1).trans (hc₁ n).1.le)

/-- The two increment bounds. The square norm is that of the literal maximum on the closed
rays, the fourth norms are bounded at every time, and `C_{1/2}` is the constant of the
plane embedding of order one half. -/
theorem lapse_traces (T : Transport K s u b h F) (D : Primitive s h) (hA : 0 ≤ A)
    (hD : D.size + eLpNorm F 2 (slab s) + tx s 1 4 F + tx s 2 8 (dt s b) ≤ ENNReal.ofReal A) :
    eLpNorm (maximum s fun z => u z - u (0,z.2)) 2 volume ≤ ENNReal.ofReal ((2*K+1)*A) ∧
      (⨆ t ∈ Icc 0 s, eLpNorm (fun y => u (t,y) - u (0,y)) 4 volume) ≤
        ENNReal.ofReal (fourCost K A) := by
  have hk := T.nonneg
  have hC : 0 ≤ Sharp.PlaneSobolev.C (1/2) := (Sharp.PlaneSobolev.C_pos half_range).le
  have hfin : D.size < ⊤ := (le_self_add.trans (le_self_add.trans le_self_add)).trans_lt
    (hD.trans_lt ENNReal.ofReal_lt_top)
  set p := eLpNorm D.path 2 (time s)
  set g := eLpNorm D.G 2 (slab s)
  set w := tx s ⊤ 4 D.W
  set e := eLpNorm D.error 2 (time s)
  set f := eLpNorm F 2 (slab s)
  set q := tx s 1 4 F
  set β := tx s 2 8 (dt s b)
  have hD' : p + g + w + e + f + q + β ≤ ENNReal.ofReal A := hD
  have hp : p ≤ ENNReal.ofReal A := le_trans (by simp only [add_assoc]; exact le_self_add) hD'
  have hge : g + e ≤ ENNReal.ofReal A := le_trans (by
    rw [show p + g + w + e + f + q + β = g + e + (p + w + f + q + β) by ring]
    exact le_self_add) hD'
  have hw : w ≤ ENNReal.ofReal A := le_trans (by
    rw [show p + g + w + e + f + q + β = w + (p + g + e + f + q + β) by ring]
    exact le_self_add) hD'
  have he : e ≤ ENNReal.ofReal A := le_add_self.trans hge
  have hf : f ≤ ENNReal.ofReal A := le_trans (by
    rw [show p + g + w + e + f + q + β = f + (p + g + w + e + q + β) by ring]
    exact le_self_add) hD'
  have hq : q ≤ ENNReal.ofReal A := le_trans (by
    rw [show p + g + w + e + f + q + β = q + (p + g + w + e + f + β) by ring]
    exact le_self_add) hD'
  have hβ : β ≤ ENNReal.ofReal A := le_add_self.trans hD'
  constructor
  · refine T.maximal.trans ((T.rate_two D hfin).trans
      ((add_le_add hf (mul_le_mul_right hge _)).trans_eq ?_))
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add hA (by positivity)]
    congr 1
    ring
  obtain ⟨P,hP,hi⟩ := T.pairs D hfin
  refine iSup₂_le fun t ht => (limit_bound T.duration.1 T.smooth_u.continuousOn hP hi ht).trans ?_
  have hB : tx s 1 4 (Transport.bulk K s b F D.E D.W) ≤ ENNReal.ofReal A + ENNReal.ofReal (2*K) *
      (ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2)) * ENNReal.ofReal A) +
        ENNReal.ofReal 2 * (ENNReal.ofReal A * (ENNReal.ofReal (4*√8) * ENNReal.ofReal A)) := by
    exact (T.bulk_four D).trans (add_le_add (add_le_add hq (mul_le_mul_right
      (D.half.four.trans (mul_le_mul_right he _)) _)) (mul_le_mul_right (mul_le_mul' hβ
        (D.sections.eight.trans (mul_le_mul_right hp _))) _))
  refine (add_le_add (add_le_add hB (mul_le_mul_right hw _)) (mul_le_mul_right hw _)).trans_eq ?_
  have h₈ : 0 ≤ √8 := Real.sqrt_nonneg _
  simp only [← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (show 0 ≤ 4*√8 by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ 2*K by positivity),← ENNReal.ofReal_mul hA,
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num)]
  rw [← ENNReal.ofReal_add hA (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine congrArg ENNReal.ofReal ?_
  unfold fourCost
  ring

end Curvature.Optical.FixedFace.Traces
