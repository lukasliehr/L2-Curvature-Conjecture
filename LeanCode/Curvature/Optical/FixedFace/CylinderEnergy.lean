import Curvature.Optical.FixedFace.Current.CylinderFlux
import Curvature.Optical.FixedFace.Current.CylinderVolume
import Curvature.Optical.FixedFace.CurvatureSize
import Curvature.Optical.FixedFace.Sources

/-!
# The spatial derivative of the second fundamental form on the face

Lemma `st:fd109-1:cylinder-energy`. The divergence theorem on the cylinder for the current of
`q(y/R)k` has flux of size `η²` at both caps. The projected sources are bounded by the curvature
size G, the Hessian of the lapse and squares of k and a, so the derivative of the cut-off form is
bounded uniformly in R. Fatou's lemma removes the cutoff, and the transfer lemma gives `D𝒦`.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open Lapse.Framed (len len_nonneg)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

/-! ## The cutoff on the face -/

/-- The fixed planar cutoff. -/
theorem exists_cutoff : ∃ q : X → ℝ, Cutoff q := by
  let b : ContDiffBump (0:X) := ⟨1,2,one_pos,one_lt_two⟩
  refine ⟨b,b.contDiff,fun y => ⟨b.nonneg,b.le_one⟩,fun y hy => ?_,fun y hy => ?_⟩
  · exact b.one_of_mem_closedBall (by simpa [b] using hy)
  · exact b.zero_of_le_dist (by simpa [b] using hy.le)

/-- The dilated cutoff as a function on the face, constant in time. -/
def faceCut (q : X → ℝ) (R : ℝ) (z : Base) : ℝ := q (R⁻¹ • z.2)

section Cut

variable {q : X → ℝ} (Q : Cutoff q) {R : ℝ} (hR : 1 ≤ R) {z : Base}
include Q

theorem faceCut_smooth : ContDiff ℝ ∞ (faceCut q R) :=
  Q.smooth.comp (contDiff_snd.const_smul _)

theorem faceCut_sq (z : Base) : faceCut q R z ^ 2 ≤ 1 :=
  pow_le_one₀ (Q.range _).1 (Q.range _).2

include hR

theorem faceCut_zero (h : 2*R < ‖z.2‖) : faceCut q R z = 0 := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  refine Q.outside _ ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_eq_div,lt_div_iff₀ hp]
  exact h

theorem faceCut_one (h : ‖z.2‖ < R) : ∀ᶠ y in 𝓝 z, faceCut q R y = 1 := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  filter_upwards [(continuous_snd.norm.continuousAt (x := z)).eventually_lt
    continuousAt_const h] with y hy
  refine Q.inside _ ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_eq_div,div_le_one hp]
  exact hy.le

end Cut

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base} {q : X → ℝ} {R N : ℝ}

local notation "𝓐" => C.cylinder v hs
local notation "𝓢" => setting B
local notation "D" => domain s

/-- The slope of the cutoff in the adapted frame. The generator direction does not contribute. -/
theorem cut_slope (Q : Cutoff q) (hN : ∀ y, ‖fderiv ℝ (fun y => q (R⁻¹ • y)) y‖ ≤ N)
    (hz : z ∈ D) : ∑ i, along D (𝓐).field (faceCut q R) i z ^ 2 ≤ 3 * (N ^ 2 * K) := by
  have hK := zero_le_one.trans C.one_le
  have hd : HasFDerivAt (faceCut q R) ((fderiv ℝ (fun y => q (R⁻¹ • y)) z.2).comp
      (ContinuousLinearMap.snd ℝ ℝ X)) z := by
    have h := ((Q.smooth.comp (contDiff_id.const_smul R⁻¹)).differentiable
      (by simp) z.2).hasFDerivAt
    exact HasFDerivAt.comp (g := fun y => q (R⁻¹ • y)) (f := fun z : Base => z.2) z h
      hasFDerivAt_snd
  have hw (i : Fin 3) : ‖((𝓐).frame z i).2‖ ^ 2 ≤ K := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change ‖(0:X)‖ ^ 2 ≤ K
      rw [norm_zero,zero_pow two_ne_zero]
      exact hK
    · have h := (C.gamma_bounds v (times_mem hs hz) ((𝓐).axes z j)).1
      have h₁ := (𝓐).axes_ortho hz j j
      rw [C.cylinder_γ v hs hz,if_pos rfl] at h₁
      rw [h₁,inv_mul_le_iff₀ (zero_lt_one.trans_le C.one_le),mul_one] at h
      exact h
  have h (i : Fin 3) : along D (𝓐).field (faceCut q R) i z ^ 2 ≤ N ^ 2 * K := by
    rw [along,hd.hasFDerivWithinAt.fderivWithin ((𝓐).unique hz),← sq_abs]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _)
      (((fderiv ℝ (fun y => q (R⁻¹ • y)) z.2).le_opNorm ((𝓐).frame z i).2).trans
        (mul_le_mul_of_nonneg_right (hN z.2) (norm_nonneg _))) 2
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (hw i) (sq_nonneg _))
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

/-- The source function of the current inequality, in the arrays of the slab. -/
def sourceSum (d : ℝ) (z : Base) : ℝ :=
  40000 * (|C.curvatureSize v hs z| ^ 2 + |B.hessianLength B.n (C.faceIn v z)| ^ 2 +
    |len (secondEntries B) (C.faceIn v z)| ^ 4 + |len B.aa (C.faceIn v z)| ^ 4) +
      10 * d * |len (secondEntries B) (C.faceIn v z)| ^ 2

/-- The current inequality on the face. -/
theorem face_current (Q : Cutoff q) (hN : ∀ y, ‖fderiv ℝ (fun y => q (R⁻¹ • y)) y‖ ≤ N)
    (hz : z ∈ D) : 1/2 * tripleSq ((𝓐).firstCut (faceCut q R)) z ≤
      Chart.divergenceWithin (𝓐).h D ((𝓐).cutCurrent (faceCut q R)) z +
        C.sourceSum v hs (3 * (N ^ 2 * K)) z := by
  have hn (p : Carrier B) : 1/2 ≤ lapse A (metric B) (clock B) p := by
    rw [lapse_eq B p]
    exact (B.lapse _ (mem_slab p)).1
  refine ((𝓐).current_bound (𝓢) hn (vacuum B) (faceCut_smooth Q).contDiffOn (faceCut_sq Q) hz
    (C.cut_slope v hs Q hN hz)).trans (le_of_eq ?_)
  rw [C.log_len v hs hz,C.hessian_face v hs hz,C.entries_len v hs hz,
    ← C.curvatureSize_goodRows v hs z,sourceSum]
  simp only [sq_abs,show ∀ x : ℝ, |x| ^ 4 = (x ^ 2) ^ 2 from fun x => by
    rw [← sq_abs x]; ring]

theorem source_integral {e d : ℝ} (H : C.Sources v hs e) (he : 0 ≤ e) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hG : eLpNorm (C.curvatureSize v hs) 2 (C.plane v hs).ν ≤ ENNReal.ofReal η) :
    Integrable (C.sourceSum v hs d) (C.plane v hs).ν ∧
      ∫ z, C.sourceSum v hs d z ∂(C.plane v hs).ν ≤
        40000 * (η ^ 2 + e ^ 2 + e ^ 4 + e ^ 4) + 10 * d * e ^ 2 := by
  have hk := C.ν_measurable v hs (C.face_continuous v hs
    (len_on (U := secondEntries B) fun p => B.kk_smooth p.1 p.2))
  have ha := C.ν_measurable v hs (C.face_continuous v hs (len_on B.aa_smooth))
  have hh := C.ν_measurable v hs (C.face_continuous v hs
    (B.hessianLength_continuous B.lapse_smooth))
  have hg := C.ν_measurable v hs (C.curvatureSize_continuous v hs)
  obtain ⟨i₁,b₁⟩ := power_integral hg two_ne_zero hη (by simpa using hG)
  obtain ⟨i₂,b₂⟩ := power_integral hh two_ne_zero he (by simpa using H.hessian)
  obtain ⟨i₃,b₃⟩ := power_integral hk four_ne_zero he (by simpa using H.second_four)
  obtain ⟨i₄,b₄⟩ := power_integral ha four_ne_zero he (by simpa using H.log_four)
  obtain ⟨i₅,b₅⟩ := power_integral hk two_ne_zero he (by simpa using H.second_two)
  have j₁ := (((i₁.add i₂).add i₃).add i₄).const_mul (40000:ℝ)
  have j₂ := i₅.const_mul (10*d)
  refine ⟨j₁.add j₂,?_⟩
  refine (integral_add j₁ j₂).trans_le ?_
  rw [integral_const_mul,integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left b₅ (by positivity))
  refine (integral_add ((i₁.add i₂).add i₃) i₄).trans_le (add_le_add ?_ b₄)
  refine (integral_add (i₁.add i₂) i₃).trans_le (add_le_add ?_ b₃)
  exact (integral_add i₁ i₂).trans_le (add_le_add b₁ b₂)

/-- The flux of the cut-off current through the caps. -/
theorem cut_flux (Q : Cutoff q) (hR : 1 ≤ R) {b : ℝ} (hb : ∀ t ∈ Icc 0 s,
      |∫ y, (𝓐).current (fun z => q (R⁻¹ • z.2) • (𝓐).kForm z) (t,y) ((𝓐).generator (t,y))
        ∂(𝓐).area t| ≤ b) :
    Integrable (Chart.divergenceWithin (𝓐).h D ((𝓐).cutCurrent (faceCut q R))) (C.plane v hs).ν ∧
      ∫ z, Chart.divergenceWithin (𝓐).h D ((𝓐).cutCurrent (faceCut q R)) z ∂(C.plane v hs).ν ≤
        2 * b := by
  have hm : ContDiffOn ℝ ∞ (faceCut q R) D := (faceCut_smooth Q).contDiffOn
  have hk : (𝓐).SmoothForm (𝓐).kForm := (𝓐).kForm_smooth (𝓢)
  have hz₀ : ∀ z ∈ D, z ∉ (Icc 0 s ×ˢ Metric.closedBall 0 (2*R) : Set Base) →
      (𝓐).cutCurrent (faceCut q R) z = 0 := fun z hz h => by
    have hy : 2*R < ‖z.2‖ := by
      by_contra hc
      exact h ⟨hz.1,by simpa using not_lt.mp hc⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    have he : currentArray D (𝓐).field (𝓐).coefficient ((𝓐).cutEntry (faceCut q R)) i z =
        faceCut q R z ^ 2 * currentArray D (𝓐).field (𝓐).coefficient
          ((𝓐).formEntry (𝓐).kForm) i z := (𝓐).faceFrame.current_mul hm hk hz i
    rw [he,faceCut_zero Q hR hy,zero_pow two_ne_zero,zero_mul,zero_smul]
  obtain ⟨hi,he⟩ := (𝓐).divergence_cylinder (((𝓐).cutCurrent_smooth (𝓢) hm).of_le (by simp))
    (isCompact_Icc.prod (isCompact_closedBall 0 (2*R))) hz₀
  have hy (t : ℝ) (ht : t ∈ Icc 0 s) (y : X) :
      (𝓐).h (t,y) ((𝓐).cutCurrent (faceCut q R) (t,y)) ((𝓐).generator (t,y)) =
        (𝓐).current (fun z => q (R⁻¹ • z.2) • (𝓐).kForm z) (t,y) ((𝓐).generator (t,y)) := by
    have hz : ((t,y) : Base) ∈ D := ⟨ht,mem_univ _⟩
    refine Eq.trans ?_ ((hk.smul hm).current_array hz 0).symm
    have ho (i : Fin 3) : (𝓐).h (t,y) ((𝓐).field i (t,y)) ((𝓐).generator (t,y)) =
        if i = 0 then 1 else 0 := (𝓐).frame_ortho hz i 0
    rw [Cylinder.Data.cutCurrent,map_sum,sum_apply]
    simp only [map_smul,smul_apply,smul_eq_mul,ho,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    rfl
  rw [C.plane_ν v hs]
  refine ⟨hi,he.trans_le ?_⟩
  simp only [hy s (right_mem_Icc.mpr hs.1.le),hy 0 (left_mem_Icc.mpr hs.1.le)]
  have h₁ := (abs_le.mp (hb s (right_mem_Icc.mpr hs.1.le))).2
  have h₂ := (abs_le.mp (hb 0 (left_mem_Icc.mpr hs.1.le))).1
  linarith

/-- The bound for the derivative of the cut-off form. -/
theorem cut_energy {b e : ℝ} (Q : Cutoff q) (hR : 1 ≤ R)
    (hN : ∀ y, ‖fderiv ℝ (fun y => q (R⁻¹ • y)) y‖ ≤ N) (H : C.Sources v hs e) (he : 0 ≤ e)
    (hG : eLpNorm (C.curvatureSize v hs) 2 (C.plane v hs).ν ≤ ENNReal.ofReal η)
    (hb : ∀ t ∈ Icc 0 s, |∫ y, (𝓐).current (fun z => q (R⁻¹ • z.2) • (𝓐).kForm z) (t,y)
      ((𝓐).generator (t,y)) ∂(𝓐).area t| ≤ b) :
    ∫⁻ z, ENNReal.ofReal (tripleSq ((𝓐).firstCut (faceCut q R)) z) ∂(C.plane v hs).ν ≤
      ENNReal.ofReal (2 * (2 * b + (40000 * (η ^ 2 + e ^ 2 + e ^ 4 + e ^ 4) +
        10 * (3 * (N ^ 2 * K)) * e ^ 2))) := by
  have hK := zero_le_one.trans C.one_le
  obtain ⟨i₁,h₁⟩ := C.cut_flux v hs Q hR hb
  obtain ⟨i₂,h₂⟩ := C.source_integral v hs H he B.range.1 (d := 3 * (N ^ 2 * K)) (by positivity) hG
  let f : Base → ℝ := fun z => 2 * (Chart.divergenceWithin (𝓐).h D
    ((𝓐).cutCurrent (faceCut q R)) z + C.sourceSum v hs (3 * (N ^ 2 * K)) z)
  have hf : Integrable f (C.plane v hs).ν := (i₁.add i₂).const_mul 2
  have hp : ∀ᵐ z ∂(C.plane v hs).ν, tripleSq ((𝓐).firstCut (faceCut q R)) z ≤ f z := by
    filter_upwards [C.ν_domain v hs] with z hz
    have h := C.face_current v hs Q hN hz
    linarith only [h]
  have hn : 0 ≤ᵐ[(C.plane v hs).ν] f := hp.mono fun z hz => (tripleSq_nonneg _ _).trans hz
  refine (lintegral_mono_ae (hp.mono fun z hz => ENNReal.ofReal_le_ofReal hz)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (integral_const_mul (2:ℝ) _).trans_le (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (integral_add i₁ i₂).trans_le (add_le_add h₁ h₂)

/-- Fatou's lemma removes the cutoff. -/
theorem full_energy (Q : Cutoff q) {a : ℝ≥0∞} (H : ∀ n : ℕ,
    ∫⁻ z, ENNReal.ofReal (tripleSq ((𝓐).firstCut (faceCut q (n+1))) z) ∂(C.plane v hs).ν ≤ a) :
    ∫⁻ z, ENNReal.ofReal (tripleSq (𝓐).firstK z) ∂(C.plane v hs).ν ≤ a := by
  have hk : (𝓐).SmoothForm (𝓐).kForm := (𝓐).kForm_smooth (𝓢)
  have hn (n : ℕ) : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal
      (tripleSq ((𝓐).firstCut (faceCut q (n+1))) z)) (C.plane v hs).ν := by
    refine (C.ν_measurable v hs ?_).aemeasurable.ennreal_ofReal
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun a _ => ((𝓐).faceFrame.firstArray_smooth (𝓐).coefficient_smooth
        ((𝓐).cut_smooth (𝓢) (faceCut_smooth Q).contDiffOn) i j a).continuousOn.pow 2
  have hl : ∀ᵐ z ∂(C.plane v hs).ν, ENNReal.ofReal (tripleSq (𝓐).firstK z) ≤
      liminf (fun n : ℕ => ENNReal.ofReal (tripleSq ((𝓐).firstCut (faceCut q (n+1))) z)) atTop := by
    filter_upwards [C.ν_domain v hs] with z hz
    refine le_liminf_of_le (by isBoundedDefault) ?_
    obtain ⟨n₀,h₀⟩ := exists_nat_gt ‖z.2‖
    filter_upwards [eventually_ge_atTop n₀] with n hn₀
    have hR : ‖z.2‖ < (n:ℝ)+1 := by
      have : (n₀:ℝ) ≤ n := by exact_mod_cast hn₀
      linarith
    have h₁ := faceCut_one Q (hn n) hR
    have hd (i : Fin 3) : along D (𝓐).field (faceCut q (n+1)) i z = 0 := by
      have h := Filter.EventuallyEq.fderivWithin_eq (𝕜 := ℝ) (s := D)
        (h₁.filter_mono nhdsWithin_le_nhds) h₁.self_of_nhds
      rw [along,h,fderivWithin_const_apply,zero_apply]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    have h : (𝓐).firstCut (faceCut q (n+1)) i j a z = faceCut q (n+1) z * (𝓐).firstK i j a z +
        along D (𝓐).field (faceCut q (n+1)) i z * (𝓐).formEntry (𝓐).kForm j a z :=
      (𝓐).faceFrame.first_mul (faceCut_smooth Q).contDiffOn hk hz i j a
    rw [h,hd,h₁.self_of_nhds,one_mul,zero_mul,add_zero]
  refine (lintegral_mono_ae hl).trans ((lintegral_liminf_le' hm).trans ?_)
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n,h⟩ := hb.exists
    exact h.trans (H n)

/-- The length of k is the length of the map `𝒦`. -/
theorem map_len (hz : z ∈ D) : √(∑ i, (𝓐).lengthSq z ((𝓐).K z ((𝓐).frame z i))) =
    len (secondEntries B) (C.faceIn v z) := by
  rw [(𝓐).K_size hz,C.entries_len v hs hz,Real.sqrt_sq (len_nonneg _ _)]

/-- The square sum of `∇_X^E k` over `X = L,e₁,e₂` and all ordered spatial slots. -/
def spatialSq (z : Base) : ℝ := ∑ i, ∑ j, ∑ a, (𝓐).nablaForm (𝓐).kForm z ((𝓐).frame z i)
  ((𝓐).spatialFrame j z) ((𝓐).spatialFrame a z) ^ 2

theorem spatialSq_nonneg (z : Base) : 0 ≤ C.spatialSq v hs z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem spatialSq_first (hz : z ∈ D) : C.spatialSq v hs z = tripleSq (𝓐).firstK z := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [Cylinder.Data.firstK,((𝓐).kForm_smooth (𝓢)).first_array hz]

theorem spatialSq_continuous : ContinuousOn (C.spatialSq v hs) D := by
  refine ContinuousOn.congr ?_ fun z hz => C.spatialSq_first v hs hz
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun a _ => ((𝓐).faceFrame.firstArray_smooth (𝓐).coefficient_smooth
      ((𝓐).kForm_smooth (𝓢)) i j a).continuousOn.pow 2

end Charts

/-- **Lemma** `st:fd109-1:cylinder-energy`. The constant is chosen after K and Λ, before the data
and the face. `F.cylinder.K` is the map `𝒦(X) = k(IX,·)` and `F.cylinder.D` its derivative on
`T*H ⊗ E`, the frame is `(L,e₁,e₂)` and the measure is `F.plane.ν = n dt dA_t`. -/
theorem cylinder_energy (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s h : ℝ) (F : Face C v s h),
      eLpNorm (C.curvatureSize v F.time) 2 F.plane.ν ≤ ENNReal.ofReal η →
        eLpNorm (fun z => √(∑ i, F.cylinder.lengthSq z (F.cylinder.K z (F.cylinder.frame z i))))
            2 F.plane.ν +
          eLpNorm (fun z => √(F.cylinder.square (F.cylinder.D F.cylinder.K) z)) 2 F.plane.ν +
            eLpNorm (fun z => √(C.spatialSq v F.time z)) 2 F.plane.ν ≤ ENNReal.ofReal (c*η) := by
  obtain ⟨q,Q⟩ := exists_cutoff
  obtain ⟨N,-,hN⟩ := Q.slope
  obtain ⟨c₁,h₁,H₁⟩ := cutoff_flux K Λ hK Q
  obtain ⟨c₂,h₂,H₂⟩ := bulk_sources K Λ hK hΛ
  have hK₀ := zero_le_one.trans hK
  let c₃ := √(2 * (2 * c₁ + (40000 * (1 + c₂ ^ 2 + c₂ ^ 4 + c₂ ^ 4) +
    10 * (3 * (N ^ 2 * K)) * c₂ ^ 2)))
  have h₃ : 0 < c₃ := Real.sqrt_pos.mpr (by positivity)
  have h₃' : c₃ ^ 2 = 2 * (2 * c₁ + (40000 * (1 + c₂ ^ 2 + c₂ ^ 4 + c₂ ^ 4) +
    10 * (3 * (N ^ 2 * K)) * c₂ ^ 2)) := Real.sq_sqrt (by positivity)
  refine ⟨c₂ + (√2 * c₃ + 2 * c₂ ^ 2) + c₃,by positivity,fun S η B C v s h F hG => ?_⟩
  have hη := B.range.1
  have hη₁ : η ^ 4 ≤ η ^ 2 := pow_le_pow_of_le_one hη B.range.2 (by norm_num)
  have H := H₂ S η B C v s h F
  have he : 0 ≤ c₂ * η := mul_nonneg h₂.le hη
  have hn (n : ℕ) : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hP : ∫⁻ z, ENNReal.ofReal (tripleSq F.cylinder.firstK z) ∂F.plane.ν ≤
      ENNReal.ofReal ((c₃ * η) ^ 2) := by
    refine C.full_energy v F.time Q fun n => (C.cut_energy v F.time Q (hn n) (hN (hn n)) H he hG
      fun t ht => (H₁ S η B C v s h F _ (hn n) t ht).2).trans (ENNReal.ofReal_le_ofReal ?_)
    have hc := mul_le_mul_of_nonneg_left hη₁ (show 0 ≤ 160000 * c₂ ^ 4 by positivity)
    rw [mul_pow c₃,h₃',mul_pow c₂,mul_pow c₂]
    linarith only [hc]
  have hR := root_norm (tripleSq_nonneg F.cylinder.firstK) (mul_nonneg h₃.le hη) hP
  have hS : eLpNorm (fun z => √(C.spatialSq v F.time z)) 2 F.plane.ν ≤
      ENNReal.ofReal (c₃ * η) := by
    refine (eLpNorm_congr_ae ?_).trans_le hR
    filter_upwards [C.ν_domain v F.time] with z hz
    rw [C.spatialSq_first v F.time hz]
  have hM : eLpNorm (fun z => √(∑ i, F.cylinder.lengthSq z
      (F.cylinder.K z (F.cylinder.frame z i)))) 2 F.plane.ν ≤ ENNReal.ofReal (c₂ * η) := by
    refine (eLpNorm_congr_ae ?_).trans_le H.second_two
    filter_upwards [C.ν_domain v F.time] with z hz using C.map_len v F.time hz
  have hk := C.ν_measurable v F.time (C.face_continuous v F.time
    (Charts.len_on (U := secondEntries B) fun p => B.kk_smooth p.1 p.2))
  have hD : eLpNorm (fun z => √(F.cylinder.square (F.cylinder.D F.cylinder.K) z)) 2 F.plane.ν ≤
      ENNReal.ofReal (√2 * (c₃ * η) + 2 * (c₂ * η) ^ 2) := by
    refine (eLpNorm_mono_ae ?_).trans (combination_norm
      (C.ν_measurable v F.time (C.spatialSq_continuous v F.time).sqrt) (hk.pow 2)
        (Real.sqrt_nonneg 2) zero_le_two (mul_nonneg h₃.le hη) (sq_nonneg _) hS
          (square_norm he H.second_four))
    filter_upwards [C.ν_domain v F.time] with z hz
    have hd := F.cylinder.D_size (setting B) hz
    rw [C.entries_len v F.time hz,← C.spatialSq_first v F.time hz] at hd
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hd.trans (le_abs_self _)
  have hη₂ : (c₂ * η) ^ 2 ≤ c₂ ^ 2 * η := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hη B.range.2 two_ne_zero) (sq_nonneg _)
  refine (add_le_add (add_le_add hM hD) hS).trans ?_
  rw [← ENNReal.ofReal_add he (by positivity),← ENNReal.ofReal_add (by positivity)
    (mul_nonneg h₃.le hη)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith only [hη₂]

end Curvature.Optical.FixedFace
