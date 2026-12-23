import Curvature.Optical.Planar.Trace.Slices
import Curvature.Optical.Massive.EnergySpace.Slices
import Curvature.Fourier.TimeSlices.Restriction
import Curvature.Heat.TimeProduct.Rule
import Curvature.Optical.Lapse.Interval
import Curvature.Sharp.Single.Primitive

/-!
# Weak time derivatives on almost every ray

For `st:fd109-3:lapse-traces`. A square integrable function with a square
integrable weak time derivative has on almost every ray an absolutely
continuous representative with a common initial value. A smooth factor may
then be moved across the derivative on that ray, without test functions.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff Interval
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X time slab openSlab)
open Sobolev (HasWeakDeriv L2Class)
open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (restriction finite_integral)
open Massive.EnergySpace (slice_ae)

section Slices

variable {s : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u v : ℝ × X → V}

/-- The `L²` integral of the sections is the integral on almost every ray. -/
theorem integral_slice (hv : MemLp v 2 (slab s)) {t : ℝ} (ht : t ∈ Icc 0 s) :
    ⇑(∫ r in (0:ℝ)..t, slice volume v r) =ᵐ[volume] fun y => ∫ r in (0:ℝ)..t, v (r,y) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let m := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hs : Ioc 0 t ⊆ Icc 0 s := fun r hr => ⟨hr.1.le,hr.2.trans ht.2⟩
  have hm : m ≤ time s := Measure.restrict_mono_set _ hs
  haveI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (by simp)
  have hp : m.prod (volume : Measure X) ≤ slab s := by
    rw [slab,time,Measure.restrict_prod_eq_prod_univ,Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono_set _ (prod_mono_left hs)
  have hq : MemLp v 2 (m.prod volume) := hv.mono_measure hp
  have hi : Integrable (slice volume v) m :=
    ((Planar.mem_time_slices hv).1.mono_measure hm).integrable one_le_two
  have hh (C : Set X) (hC : volume C < ⊤) : Integrable v (m.prod (volume.restrict C)) := by
    haveI : IsFiniteMeasure ((volume : Measure X).restrict C) := isFiniteMeasure_restrict.mpr hC.ne
    have he : m.prod ((volume : Measure X).restrict C) =
        (m.prod (volume : Measure X)).restrict (univ ×ˢ C) := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    refine MemLp.integrable (q := 2) one_le_two ?_
    rw [he]
    exact hq.restrict _
  simp_rw [intervalIntegral.integral_of_le ht.1]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun C _ hC => finite_integral (Lp.memLp _) hC)
    (fun C _ hC => (hh C hC).integral_prod_right) fun C _ hC => ?_
  calc
    _ = restriction hC (∫ r, slice volume v r ∂m) := rfl
    _ = ∫ r, restriction hC (slice volume v r) ∂m :=
      ((restriction hC).integral_comp_comm hi).symm
    _ = ∫ r, ∫ y in C, v (r,y) ∂volume ∂m :=
      integral_congr_ae (((slice_ae hv).filter_mono (ae_mono hm)).mono fun r hr =>
        integral_congr_ae (ae_restrict_of_ae hr))
    _ = _ := integral_integral_swap (hh C hC)

/-- One initial value serves almost every section and almost every ray. -/
theorem ray_representation (hs : 0 < s) (hu : MemLp u 2 (slab s)) (hv : MemLp v 2 (slab s))
    (hw : HasWeakDeriv volume (openSlab s) [(1,0)] u v) :
    ∃ w : X → V, StronglyMeasurable w ∧ ∀ᵐ t ∂time s,
      (fun y => u (t,y)) =ᵐ[volume] fun y => w y + ∫ r in (0:ℝ)..t, v (r,y) := by
  obtain ⟨U,hU⟩ := Planar.time_representation hs hu hv hw
  have ha : U =ᵐ[time s] slice volume u := by rw [Sharp.time_open]; exact hU.ae
  refine ⟨U 0,Lp.stronglyMeasurable _,?_⟩
  filter_upwards [ha,slice_ae hu,ae_restrict_mem measurableSet_Icc] with t he hh ht
  have hi := hU.increment 0 (left_mem_Icc.mpr hs.le) t ht
  have hn : slice volume u t = U 0 + ∫ r in (0:ℝ)..t, slice volume v r := by
    rw [← he,← hi]
    abel
  refine hh.symm.trans ?_
  rw [hn]
  filter_upwards [Lp.coeFn_add (U 0) (∫ r in (0:ℝ)..t, slice volume v r),integral_slice hv ht]
    with y h₁ h₂
  rw [h₁,Pi.add_apply,h₂]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Two measurable functions which agree on almost every section agree on the slab. -/
theorem ae_of_sections (hu : AEStronglyMeasurable u (slab s)) (hv : AEStronglyMeasurable v (slab s))
    (h : ∀ᵐ t ∂time s, (fun y => u (t,y)) =ᵐ[volume] fun y => v (t,y)) : u =ᵐ[slab s] v := by
  have hz : Sharp.tx s 2 2 (u - v) = 0 := by
    refine (eLpNorm_congr_ae (h.mono fun t ht => ?_)).trans eLpNorm_zero
    refine (eLpNorm_congr_ae (ht.mono fun y hy => ?_)).trans eLpNorm_zero
    exact sub_eq_zero.mpr hy
  rw [Sharp.tx_two (hu.sub hv)] at hz
  exact ((eLpNorm_eq_zero_iff (hu.sub hv) two_ne_zero).mp hz).mono fun z hz => sub_eq_zero.mp hz

/-- The representative on almost every ray, jointly measurable on the slab. -/
theorem joint_representation (hs : 0 < s) (hu : MemLp u 2 (slab s)) (hv : MemLp v 2 (slab s))
    (hm : StronglyMeasurable v) (hw : HasWeakDeriv volume (openSlab s) [(1,0)] u v)
    (hf : ∀ᵐ y ∂volume, Sharp.majorant s v y < ⊤) :
    ∃ w : X → V, u =ᵐ[slab s] fun z => w z.2 + Sharp.primitive s v z := by
  obtain ⟨w,hw,h⟩ := ray_representation hs hu hv hw
  refine ⟨w,ae_of_sections hu.1 ?_ ?_⟩
  · exact (hw.comp_snd.add (Sharp.primitive_measurable s hm)).aestronglyMeasurable
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with t ht hr
  filter_upwards [ht,hf] with y hy hm
  rw [hy,Sharp.primitive_eq_volume hr hm,intervalIntegral.integral_of_le hr.1,
    integral_Icc_eq_integral_Ioc]

end Slices

variable {s a t K c : ℝ} {μ β f g e : ℝ → ℝ}

theorem ray_ftc (hβ : ContDiffOn ℝ 1 β (Icc 0 s)) (hs : 0 < s) (ha : a ∈ Icc 0 s)
    (ht : t ∈ Icc 0 s) (h : a ≤ t) :
    (∫ r in a..t, derivWithin β (Icc 0 s) r) = β t - β a := by
  have hd := hβ.continuousOn_derivWithin (uniqueDiffOn_Icc hs) le_rfl
  have hh := (Lapse.interval_ftc hβ.continuousOn hd (fun r hr =>
    (hβ.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)) ha.1 h ht.2).2
  rw [intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc,hh]

/-- The absolutely continuous function with a given initial value and derivative. -/
def primitive (c : ℝ) (g : ℝ → ℝ) (r : ℝ) := c + ∫ q in (0:ℝ)..r, g q

theorem primitive_continuous (hs : 0 ≤ s) (hg : IntegrableOn g (Icc 0 s)) :
    ContinuousOn (primitive c g) (Icc 0 s) := by
  have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := s) (f := g)
    (μ := volume) (by rwa [uIcc_of_le hs])
  rw [uIcc_of_le hs] at h
  exact continuousOn_const.add h

/-- Integration by parts on one ray with an absolutely continuous factor. -/
theorem ray_product (hs : 0 < s) (hβ : ContDiffOn ℝ 1 β (Icc 0 s))
    (hg : IntegrableOn g (Icc 0 s)) (c : ℝ) (ha : a ∈ Icc 0 s) (ht : t ∈ Icc 0 s) (h : a ≤ t) :
    β t * primitive c g t - β a * primitive c g a =
      (∫ r in a..t, derivWithin β (Icc 0 s) r * primitive c g r) + ∫ r in a..t, β r * g r := by
  have hd := hβ.continuousOn_derivWithin (uniqueDiffOn_Icc hs) le_rfl
  have hsub : Icc a t ⊆ Icc 0 s := Icc_subset_Icc ha.1 ht.2
  have hi (r q : ℝ) (hr : r ∈ Icc 0 s) (hq : q ∈ Icc 0 s) : IntervalIntegrable g volume r q :=
    (hg.mono_set (uIcc_subset_Icc hr hq)).intervalIntegrable
  have hj (r q : ℝ) (hr : r ∈ Icc 0 s) (hq : q ∈ Icc 0 s) :
      IntervalIntegrable (derivWithin β (Icc 0 s)) volume r q :=
    (hd.mono (uIcc_subset_Icc hr hq)).intervalIntegrable
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hz : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr hs.le
  refine Heat.time_product L h (g := fun r => (derivWithin β (Icc 0 s) r,g r))
    (U := fun r => (β r,primitive c g r)) ?_ ?_ ?_
  · have hsub' : Ioo a t ⊆ Icc 0 s := Ioo_subset_Icc_self.trans hsub
    exact ((hd.integrableOn_Icc).mono_set hsub').prodMk (hg.mono_set hsub')
  · exact (hβ.continuousOn.mono hsub).prodMk ((primitive_continuous hs.le hg).mono hsub)
  · intro r hr
    have hr' := hsub hr
    have hp : (∫ q in a..r, (derivWithin β (Icc 0 s) q,g q)) =
        (∫ q in a..r, derivWithin β (Icc 0 s) q,∫ q in a..r, g q) := by
      simp only [intervalIntegral.integral_of_le hr.1]
      exact integral_pair (hj a r ha hr').1 (hi a r ha hr').1
    rw [hp,ray_ftc hβ hs ha hr' hr.1]
    refine Prod.ext ?_ ?_
    · change β r = β a + (β r - β a)
      ring
    · change primitive c g r = primitive c g a + _
      rw [primitive,primitive,add_assoc,
        intervalIntegral.integral_add_adjacent_intervals (hi 0 a hz ha) (hi a r ha hr')]

/-- An increment on one ray, after moving the smooth factor across the derivative. -/
theorem ray_increment (hs : 0 < s) (hμ : ContDiffOn ℝ 1 μ (Icc 0 s))
    (hβ : ContDiffOn ℝ 1 β (Icc 0 s)) (hf : ContinuousOn f (Icc 0 s))
    (hg : IntegrableOn g (Icc 0 s)) (he : IntegrableOn e (Icc 0 s))
    (hK : ∀ r ∈ Icc 0 s, |β r| ≤ K)
    (hd : ∀ᵐ r ∂time s, derivWithin μ (Icc 0 s) r = -2*β r*(g r + e r) + f r)
    (c : ℝ) (ha : a ∈ Icc 0 s) (ht : t ∈ Icc 0 s) (h : a ≤ t) :
    |μ t - μ a| ≤ (∫ r, (|f r| + 2*K*|e r| +
        2*|derivWithin β (Icc 0 s) r * primitive c g r|) ∂time s) +
      2*K*|primitive c g t| + 2*K*|primitive c g a| := by
  have hk : 0 ≤ K := (abs_nonneg _).trans (hK a ha)
  have hsub : Icc a t ⊆ Icc 0 s := Icc_subset_Icc ha.1 ht.2
  let w := primitive c g
  let d := derivWithin β (Icc 0 s)
  have hw : ContinuousOn w (Icc 0 s) := primitive_continuous hs.le hg
  have hdc : ContinuousOn d (Icc 0 s) :=
    hβ.continuousOn_derivWithin (uniqueDiffOn_Icc hs) le_rfl
  have hi {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Icc 0 s)) : IntervalIntegrable φ volume a t :=
    (hφ.mono_set (uIcc_subset_Icc ha ht)).intervalIntegrable
  have h₁ : IntegrableOn (fun r => β r * g r) (Icc 0 s) :=
    hg.continuousOn_mul hβ.continuousOn isCompact_Icc
  have h₂ : IntegrableOn (fun r => β r * e r) (Icc 0 s) :=
    he.continuousOn_mul hβ.continuousOn isCompact_Icc
  have h₃ : IntegrableOn (fun r => d r * w r) (Icc 0 s) := (hdc.mul hw).integrableOn_Icc
  have h₄ : IntegrableOn f (Icc 0 s) := hf.integrableOn_Icc
  let Ψ (r : ℝ) := f r - 2*(β r * e r) + 2*(d r * w r)
  have hΨ : IntegrableOn Ψ (Icc 0 s) := (h₄.sub (h₂.const_mul 2)).add (h₃.const_mul 2)
  have hE : μ t - μ a = (∫ r in a..t, Ψ r) - 2*(β t * w t) + 2*(β a * w a) := by
    have hp := ray_product hs hβ hg c ha ht h
    have hI : (∫ r in a..t, derivWithin μ (Icc 0 s) r) =
        ∫ r in a..t, (Ψ r - 2*(d r * w r) - 2*(β r * g r)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le h]
      have hd' := (ae_restrict_iff' measurableSet_Icc).mp hd
      filter_upwards [hd'] with r hr hx
      rw [hr (hsub (Ioc_subset_Icc_self hx))]
      ring
    rw [← ray_ftc hμ hs ha ht h,hI,intervalIntegral.integral_sub
      ((hi hΨ).sub ((hi h₃).const_mul 2)) ((hi h₁).const_mul 2),
      intervalIntegral.integral_sub (hi hΨ) ((hi h₃).const_mul 2),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    linear_combination 2 * hp
  have hB : IntegrableOn (fun r => |f r| + 2*K*|e r| + 2*|d r * w r|) (Icc 0 s) :=
    (h₄.abs.add (he.abs.const_mul _)).add (h₃.abs.const_mul _)
  have hF : |∫ r in a..t, Ψ r| ≤ ∫ r, (|f r| + 2*K*|e r| + 2*|d r * w r|) ∂time s := by
    refine (intervalIntegral.abs_integral_le_integral_abs h).trans ?_
    rw [intervalIntegral.integral_of_le h]
    refine (setIntegral_mono_set hΨ.abs (.of_forall fun _ => abs_nonneg _)
      (Ioc_subset_Icc_self.trans hsub).eventuallyLE).trans
      (setIntegral_mono_on hΨ.abs hB measurableSet_Icc fun r hr => ?_)
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK r hr) (abs_nonneg _))
        (by norm_num)
    · rw [abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hc (r : ℝ) (hr : r ∈ Icc 0 s) : |2*(β r * w r)| ≤ 2*K*|w r| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK r hr) (abs_nonneg _))
      (by norm_num)
  rw [hE]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add hF (hc t ht))) (hc a ha))

end Curvature.Optical.FixedFace.Traces
