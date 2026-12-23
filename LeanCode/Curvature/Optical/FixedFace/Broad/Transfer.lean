import Curvature.Optical.FixedFace.Broad.FamilyTransfer

/-!
# First angular estimates with broad ray coefficients

`st:first-angular:broad-transfer:main`. The quotient `p/b` is integrated along the rays, which gives
`|p| ≤ 2K(η+e)` for every `e ≥ r`. The remaining magnitudes are dominated by the sum of the face
lengths, whose time supremum is controlled by η, and by the sum of the four fields of small ray
norm. One family of cases with a free number e gives the same constant for `e = h` and `e = C₀η`.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry (ChartNorm)
open Cylinder (Base domain)
open PlaneEnergy (rayNorm)
open Sharp (X)
open Sharp.Frame (SlabField Smooth)

/-- A continuous function on the plane obeys its essential bound at every point. -/
theorem cap_pointwise {K : ℝ} (P : Heat.Plane.Comparable K) {f : X → ℝ} (hf : Continuous f) {A : ℝ}
    (h : eLpNorm f ⊤ P.μ ≤ ENNReal.ofReal A) (hA : 0 ≤ A) (x : X) : |f x| ≤ A := by
  rw [Sharp.Frame.leaf_top,eLpNorm_exponent_top] at h
  have ho : IsOpen {x | A < |f x|} := isOpen_lt continuous_const hf.abs
  have h₀ : volume {x | A < |f x|} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp (ae_le_eLpNormEssSup (f := f)
      (μ := (volume : Measure X))))
    change ¬ ‖f x‖ₑ ≤ _
    refine not_le.mpr (h.trans_lt ?_)
    rw [Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff (hA.trans_lt hx)).mpr hx
  by_contra hx
  have he : {x | A < |f x|} = ∅ := (ho.measure_eq_zero_iff volume).mp h₀
  exact (he ▸ (not_le.mp hx : x ∈ {x | A < |f x|}) : x ∈ (∅ : Set X)).elim

namespace FaceDirection

variable {K Λ s h η : ℝ} (I : FaceDirection K Λ s h η)

/-- The time zero slice of a magnitude is continuous. -/
theorem slice_continuous (m : TurnLength) : Continuous fun x : X => I.length m (I.point (0,x)) := by
  have h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr I.slab.time.1.le
  refine continuousOn_univ.mp ((((I.length_continuousOn m).comp I.point_continuousOn
    I.point_maps).comp (continuous_const.prodMk continuous_id).continuousOn) fun x _ => ?_)
  exact ⟨h₀,mem_univ x⟩

/-- `|p| ≤ 2K(η+e)` on the whole face for every `e ≥ r`. -/
theorem lapse_point {e : ℝ} (he : 0 ≤ e) (hr : I.raySum ≤ ENNReal.ofReal e)
    (hc : I.capNorm ⊤ .p ≤ ENNReal.ofReal (K*η)) {y : Base} (hy : y ∈ domain s) :
    I.length .p (I.point y) ≤ 2*K*(η+e) := by
  have hK : 0 < K := zero_lt_one.trans_le I.one_le
  have hη := I.slab.range.1
  have hs := full I.slab
  let F : SlabField 0 0 := I.coords.onFace I.level I.quotient
  have hF : Smooth s F := I.coords.onFace_smooth I.level hs I.quotient_smooth
  have hv {z : Base} (hz : z ∈ domain s) : I.leaf.length F z = |I.quotient (I.point z)| :=
    I.coords.length_scalar I.level hs hz I.quotient
  have hd {z : Base} (hz : z ∈ domain s) : I.leaf.length (I.leaf.DL F) z ≤ K*I.rays z := by
    have hq := I.point_maps hz
    have h₂ : I.leaf.length (I.leaf.DL F) z = |fderivWithin ℝ I.quotient (Lapse.slab s)
        (I.point z) (L I.slab I.coords.U (I.point z))| :=
      (congrArg (Tensor.metricNorm (I.leaf.flat z))
        (I.coords.DL_onFace I.level hs I.quotient_smooth hz)).trans
          (I.coords.length_scalar I.level hs hz fun p => fderivWithin ℝ I.quotient
            (Lapse.slab s) p (L I.slab I.coords.U p))
    have hL : L I.slab I.coords.U (I.point z) = I.wave.L (I.point z) I.θ := (I.opposite.L hq).symm
    rw [h₂,hL,I.outgoing_quotient hq,abs_neg]
    obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := I.wave) hq.1 (mem_univ I.θ)
    have hW := AngularGeometry.PositivePhase.W_screen (P := I.wave) hq.1 (mem_univ I.θ) I.turn
    have a₁ := hb.value_le hq.1 (mem_univ I.θ) hW (I.wave.jet (I.point z) I.θ).zeta
    have a₂ := hb.value_le hq.1 (mem_univ I.θ) hW (I.wave.jet (I.point z) I.θ).U
    have a₃ := I.W_mul hz (I.single_rays (y := z)).2.2 (I.rays_nonneg z)
    rw [I.first_length hz 1,I.first_length hz 3,mul_add] at a₃
    exact (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans a₃)
  have hi (x : X) : ∫ t in Icc 0 s, K*I.rays (t,x) ≤ K*e := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (I.leaf.ray_integral I.rays_continuous he (I.rayNorm_le.trans hr) x) hK.le
  have h₀ : (0,y.2) ∈ domain s := ⟨left_mem_Icc.mpr I.slab.time.1.le,mem_univ _⟩
  have hR := I.leaf.ray_estimate (A := 0) hF (a := fun _ => 0) continuousOn_const
    (fun _ _ => le_rfl) (I.rays_continuous.const_mul K)
    (fun z _ => mul_nonneg hK.le (I.rays_nonneg z)) (fun _ => by simp)
      (fun z hz => by
        rw [zero_mul,zero_add]
        exact hd hz) hy.1 y.2
  rw [Real.exp_zero,one_mul,hv h₀] at hR
  have hR' : |I.quotient (I.point y)| ≤ |I.quotient (I.point (0,y.2))| + K*e :=
    (hv hy).symm.trans_le (hR.trans (add_le_add_right (hi y.2) _))
  have hp : |I.p (I.point (0,y.2))| ≤ K*η :=
    (le_abs_self _).trans (cap_pointwise (I.leaf.P 0) (I.slice_continuous .p) hc
      (mul_nonneg hK.le hη) y.2)
  have b₀ := I.wave_range (I.point_maps h₀)
  have b₁ := I.wave_range (I.point_maps hy)
  have p₀ := I.wave_pos (I.point_maps h₀)
  have p₁ := I.wave_pos (I.point_maps hy)
  have q₀ : |I.quotient (I.point (0,y.2))| ≤ 5/4*(K*η) := by
    rw [quotient,abs_div,abs_of_pos p₀,div_le_iff₀ p₀]
    nlinarith [mul_nonneg hK.le hη,b₀.1]
  have hq : I.length .p (I.point y) = I.wave.b (I.point y) I.θ*|I.quotient (I.point y)| := by
    change |I.p (I.point y)| = _
    rw [quotient,abs_div,abs_of_pos p₁,mul_div_cancel₀ _ p₁.ne']
  rw [hq]
  have hm := mul_le_mul b₁.2 (hR'.trans (add_le_add_left q₀ _)) (abs_nonneg _) (by norm_num)
  nlinarith [mul_nonneg hK.le hη,mul_nonneg hK.le he]

theorem lapse_eight (hc : I.capNorm ⊤ .p ≤ ENNReal.ofReal (K*η)) {y : Base} (hy : y ∈ domain s) :
    I.length .p (I.point y) ≤ 8*K := by
  have h := I.lapse_point I.small.1 I.raySum_le hc hy
  have hη := I.slab.range.2
  have hh := I.small.2
  have hK := I.one_le
  nlinarith

/-! ### Norms of functions on the face -/

/-- One of the five norms of a nonnegative function on the face. -/
def gauge (N : ChartNorm) (g : Base → ℝ) : ℝ≥0∞ :=
  N.eval s I.leaf.weight fun y => ENNReal.ofReal (g y)

variable {I} {N : ChartNorm} {f g : Base → ℝ}

theorem cut_measurable (hf : ContinuousOn f (domain s)) :
    Measurable ((domain s).indicator fun y => ENNReal.ofReal (f y)) := by
  classical
  rw [← piecewise_eq_indicator]
  exact (ENNReal.continuous_ofReal.comp_continuousOn hf).measurable_piecewise continuousOn_const
    (measurableSet_Icc.prod .univ)

theorem cut_gauge : N.eval s I.leaf.weight ((domain s).indicator fun y => ENNReal.ofReal (f y)) ≤
    I.gauge N f := N.mono fun _ hz => (indicator_of_mem (s := domain s) hz _).le

theorem gauge_mono (h : ∀ y ∈ domain s, f y ≤ g y) : I.gauge N f ≤ I.gauge N g :=
  N.mono fun _ hz => ENNReal.ofReal_le_ofReal (h _ hz)

theorem gauge_add (hf : ContinuousOn f (domain s)) (hg : ContinuousOn g (domain s)) :
    I.gauge N (fun y => f y + g y) ≤ I.gauge N f + I.gauge N g := by
  refine (N.mono fun z hz => ?_).trans ((N.add_le (cut_measurable hf) (cut_measurable hg)).trans
    (add_le_add cut_gauge cut_gauge))
  rw [Pi.add_apply,indicator_of_mem (s := domain s) hz,indicator_of_mem (s := domain s) hz]
  exact ENNReal.ofReal_add_le

theorem gauge_mul (hf : ContinuousOn f (domain s)) {c : ℝ} (hc : 0 ≤ c) :
    I.gauge N (fun y => c*f y) ≤ ENNReal.ofReal c*I.gauge N f := by
  refine (N.mono fun z hz => ?_).trans ((N.smul c.toNNReal (cut_measurable hf)).trans_le
    (mul_le_mul_right cut_gauge _))
  rw [indicator_of_mem (s := domain s) hz]
  exact (ENNReal.ofReal_mul hc).le

theorem gauge_sum {ι : Type*} (t : Finset ι) {f : ι → Base → ℝ}
    (hf : ∀ i, ContinuousOn (f i) (domain s)) :
    I.gauge N (fun y => ∑ i ∈ t, f i y) ≤ ∑ i ∈ t, I.gauge N (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,gauge,ENNReal.ofReal_zero]
    exact N.zero.le
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (gauge_add (hf a) (continuousOn_finsetSum _ fun i _ => hf i)).trans
      (add_le_add_right ih _)

theorem norm_gauge (A : Set Base) {m : TurnLength}
    (h : ∀ y ∈ domain s, I.length m (I.point y) ≤ g y) : I.norm A N m ≤ I.gauge N g := by
  refine (I.norm_restrict A N).trans (N.mono fun z hz => ?_)
  rw [indicator_of_mem (mem_univ z),magnitude,indicator_of_mem (s := domain s) hz]
  exact ENNReal.ofReal_le_ofReal (h z hz)

end FaceDirection

end Curvature.Optical.FixedFace
