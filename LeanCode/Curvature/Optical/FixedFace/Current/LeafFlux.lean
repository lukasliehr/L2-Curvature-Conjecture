import Curvature.Optical.Estimates.Cutoff
import Curvature.Optical.FixedFace.Current.LeafBound
import Curvature.Optical.FixedFace.Current.LeafVolume
import Curvature.Optical.Lapse.Leaf.Estimates

/-!
# The flux of the leaf current through a cut

For `st:fd109-1:cutoff-flux`. Multiply the second fundamental form by `λ = ξ(w-v) q(y/R)`, with a
fixed cutoff `ξ` in the level. The divergence theorem on the half leaf `w ≤ v` turns the flux
through the cut into the integral of the divergence, which is bounded by the leaf norms of the
connection. The current is quadratic in `λ`, so only the factor `q(y/R)²` remains on the cut.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Cylinder (Base)
open Heat.Plane (X)
open GlobalChart (sobolevFactor)
open Lapse.Framed (len len_nonneg len_continuous)

/-- A smooth planar cutoff with values in `[0,1]`, supported on the disk of radius two and equal
to one on the unit disk. -/
structure Cutoff (q : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  range : ∀ y, q y ∈ Icc (0:ℝ) 1
  inside : ∀ y, ‖y‖ ≤ 1 → q y = 1
  outside : ∀ y, 2 < ‖y‖ → q y = 0

namespace Cutoff

variable {q : X → ℝ} (Q : Cutoff q)
include Q

theorem compact : HasCompactSupport q :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun y hy => by
    by_contra h
    exact hy (Q.outside y (by simpa using h))

/-- The slope of a cutoff. -/
theorem slope : ∃ N : ℝ, 0 ≤ N ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ y,
    ‖fderiv ℝ (fun y => q (R⁻¹ • y)) y‖ ≤ N := by
  obtain ⟨N,hN⟩ := (Q.compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (Q.smooth.continuous_fderiv (by simp))
  refine ⟨N,(norm_nonneg _).trans (hN 0),fun {R} hR y => ?_⟩
  rw [fderiv_dilate (Q.smooth.differentiable (by simp)),norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hR))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)).trans (hN _)

end Cutoff

/-- The fixed cutoff in the level. -/
def levelBump : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,one_lt_two⟩

/-- The multiplier `ξ(w-v) q(y/R)` on the half leaf. -/
def leafCut (q : X → ℝ) (R v : ℝ) (z : Base) : ℝ := levelBump (z.1 - v) * q (R⁻¹ • z.2)

section LeafCut

variable {q : X → ℝ} (Q : Cutoff q) {R v : ℝ}
include Q

theorem leafCut_smooth : ContDiff ℝ ∞ (leafCut q R v) :=
  (levelBump.contDiff.comp (contDiff_fst.sub contDiff_const)).mul
    (Q.smooth.comp (contDiff_snd.const_smul _))

theorem leafCut_sq (z : Base) : leafCut q R v z ^ 2 ≤ 1 := by
  have h₁ := Q.range (R⁻¹ • z.2)
  have h₂ : 0 ≤ levelBump (z.1 - v) := levelBump.nonneg
  exact pow_le_one₀ (mul_nonneg h₂ h₁.1) (mul_le_one₀ levelBump.le_one h₁.1 h₁.2)

theorem leafCut_zero (hR : 1 ≤ R) {z : Base}
    (hz : z ∉ (Metric.closedBall v 2 ×ˢ Metric.closedBall 0 (2*R) : Set Base)) :
    leafCut q R v z = 0 := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  rw [mem_prod,not_and_or] at hz
  obtain hz | hz := hz
  · have h : levelBump (z.1 - v) = 0 := levelBump.zero_of_le_dist (by
      rw [Metric.mem_closedBall,not_le,Real.dist_eq] at hz
      rw [Real.dist_eq,sub_zero]
      exact hz.le)
    rw [leafCut,h,zero_mul]
  · have h : q (R⁻¹ • z.2) = 0 := Q.outside _ (by
      rw [Metric.mem_closedBall,not_le,dist_zero_right] at hz
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_eq_div,lt_div_iff₀ hp]
      exact hz)
    rw [leafCut,h,mul_zero]

omit Q in
theorem leafCut_face (y : X) : leafCut q R v (v,y) = q (R⁻¹ • y) := by
  have h : levelBump (v - v) = 1 := levelBump.one_of_mem_closedBall (by simp [levelBump])
  change levelBump (v - v) * _ = _
  rw [h,one_mul]

/-- The slope of the multiplier is bounded independently of the level and of the dilation. -/
theorem leafCut_slope : ∃ N : ℝ, 0 ≤ N ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ v z,
    ‖fderiv ℝ (leafCut q R v) z‖ ≤ N := by
  obtain ⟨N,hN,hq⟩ := Q.slope
  obtain ⟨M,hM⟩ := (levelBump.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((levelBump.contDiff (n := (⊤:ℕ∞))).continuous_fderiv (by simp))
  have hM₀ := (norm_nonneg _).trans (hM 0)
  refine ⟨N+M,add_nonneg hN hM₀,fun {R} hR v z => ?_⟩
  have h₁ : HasFDerivAt (fun z : Base => levelBump (z.1 - v))
      ((fderiv ℝ levelBump (z.1 - v)).comp (ContinuousLinearMap.fst ℝ ℝ X)) z := by
    have h := ((levelBump.contDiff (n := (⊤:ℕ∞))).differentiable (by simp) (z.1 - v)).hasFDerivAt
    exact HasFDerivAt.comp (g := levelBump) (f := fun z : Base => z.1 - v) z h
      (hasFDerivAt_fst.sub_const v)
  have h₂ : HasFDerivAt (fun z : Base => q (R⁻¹ • z.2))
      ((fderiv ℝ (fun y => q (R⁻¹ • y)) z.2).comp (ContinuousLinearMap.snd ℝ ℝ X)) z := by
    have h := ((Q.smooth.comp (contDiff_id.const_smul R⁻¹)).differentiable
      (by simp) z.2).hasFDerivAt
    exact HasFDerivAt.comp (g := fun y => q (R⁻¹ • y)) (f := fun z : Base => z.2) z h
      hasFDerivAt_snd
  have h₃ : fderiv ℝ (leafCut q R v) z = _ := (h₁.mul h₂).fderiv
  have h₄ := Q.range (R⁻¹ • z.2)
  have h₅ : 0 ≤ levelBump (z.1 - v) := levelBump.nonneg
  rw [h₃]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg h₅]
    refine (mul_le_of_le_one_left (norm_nonneg _) levelBump.le_one).trans ?_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ X)).trans
      (hq hR _)
  · rw [norm_smul,Real.norm_of_nonneg h₄.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) h₄.2).trans ?_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ X)).trans
      (hM _)

end LeafCut

private theorem lintegral_sq {Y : Type*} [MeasurableSpace Y] (f : Y → ℝ) (μ : Measure Y) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  simp only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] at h
  refine Eq.trans (lintegral_congr fun x => ?_) h.symm
  rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {t v : ℝ} {z : Base}

/-- The leaf current `J_F(V)` of the second fundamental form in the direction of the unit normal
of the level. -/
def normalCurrent (p : ChartPoint) : ℝ :=
  ∑ i : Fin 3, leafCurrent B i p * B.g p (B.e i.succ p).2 (V B C.U p)

/-- The adapted frame has bounded coordinates. -/
theorem leafFrame_norm (ht : t ∈ Icc 0 S) (i : Fin 3) (z : Base) :
    ‖C.leafFrame t i z‖ ^ 2 ≤ K := by
  have h := (C.comparable t ht z (C.leafFrame t i z)).1
  rw [push_leafFrame] at h
  have h₁ : B.g (t,C.Φ t z) (B.e i.succ (C.onLeaf t z)).2 (B.e i.succ (C.onLeaf t z)).2 = 1 :=
    (frame_metric (C.onLeaf_mem ht z) i i).trans (if_pos rfl)
  rw [h₁,inv_mul_le_iff₀ (zero_lt_one.trans_le C.one_le),mul_one] at h
  refine le_trans ?_ h
  rw [Prod.norm_def]
  obtain ⟨h₂,-⟩ | ⟨h₂,-⟩ := max_cases ‖(C.leafFrame t i z).1‖ ‖(C.leafFrame t i z).2‖
  · rw [h₂,Real.norm_eq_abs,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [h₂]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem cut_gradient (ht : t ∈ Icc 0 S) {m : Base → ℝ} (hm : ContDiff ℝ ∞ m) {N : ℝ}
    (hN : ∀ z, ‖fderiv ℝ m z‖ ≤ N) (hz : z ∈ half v) :
    ∑ i, along (half v) (C.leafFrame t) m i z ^ 2 ≤ 3 * (N ^ 2 * K) := by
  have h (i : Fin 3) : along (half v) (C.leafFrame t) m i z ^ 2 ≤ N ^ 2 * K := by
    rw [along,within_half hm hz,← sq_abs]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (((fderiv ℝ m z).le_opNorm
      (C.leafFrame t i z)).trans (mul_le_mul_of_nonneg_right (hN z) (norm_nonneg _))) 2
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (C.leafFrame_norm ht i z) (sq_nonneg _))
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

/-- The integral of the bound for the divergence is at most the square of `η`. -/
theorem half_integral (ht : t ∈ Icc 0 S) {d : ℝ} (hd : 0 ≤ d) :
    ∫⁻ z, ENNReal.ofReal (10000 * (len (B.d B.spatial) (C.onLeaf t z) ^ 2 +
        len B.spatial (C.onLeaf t z) ^ 4) + 12 * d * len B.spatial (C.onLeaf t z) ^ 2)
          ∂C.leafVolume t (half v) ≤
      ENNReal.ofReal ((10000 * (1 + (sobolevFactor Λ ^ (3/2:ℝ)) ^ 2) + 12 * d) * η ^ 2) := by
  have H := B.leaf_bounds ht
  have hη := H.nonneg
  have hη₁ : η ^ 2 ≤ 1 := pow_le_one₀ hη B.range.2
  have hc : Continuous (C.Φ t) := (C.slice_contDiff t).continuous
  have ha : Measurable fun z => len B.spatial (C.onLeaf t z) :=
    ((len_continuous B.spatial_smooth ht).comp hc).measurable
  have hM : Measurable fun z => len (B.d B.spatial) (C.onLeaf t z) :=
    ((len_continuous (B.d_smooth B.spatial_smooth) ht).comp hc).measurable
  let μ := C.leafVolume t (half v)
  have h₁ : ∫⁻ z, ENNReal.ofReal (len B.spatial (C.onLeaf t z) ^ 2) ∂μ ≤
      ENNReal.ofReal (η ^ 2) := by
    rw [lintegral_sq,ENNReal.ofReal_pow hη]
    exact pow_le_pow_left' ((C.half_norm ht (fun x => len B.spatial (t,x)) 2).trans H.spatial) 2
  have h₂ : ∫⁻ z, ENNReal.ofReal (len (B.d B.spatial) (C.onLeaf t z) ^ 2) ∂μ ≤
      ENNReal.ofReal (η ^ 2) := by
    rw [lintegral_sq,ENNReal.ofReal_pow hη]
    exact pow_le_pow_left' ((C.half_norm ht (fun x => len (B.d B.spatial) (t,x)) 2).trans
      H.d_spatial) 2
  have h₃ : ∫⁻ z, ENNReal.ofReal (len B.spatial (C.onLeaf t z) ^ 4) ∂μ ≤
      ENNReal.ofReal ((sobolevFactor Λ ^ (3/2:ℝ)) ^ 2 * η ^ 2) := by
    have he (z : Base) : len B.spatial (C.onLeaf t z) ^ 4 =
        (len B.spatial (C.onLeaf t z) ^ 2) ^ 2 := by ring
    have h := (C.half_norm (v := v) ht (fun x => len B.spatial (t,x) ^ 2) 2).trans
      ((congrArg _ (B.leaf_volume ht)).trans_le H.connection_square)
    have hs : 0 ≤ sobolevFactor Λ ^ (3/2:ℝ) * η ^ 2 := by
      have := zero_le_one.trans (ReferenceLapse.one_le_sobolev H.one)
      positivity
    simp only [he]
    rw [lintegral_sq]
    refine (pow_le_pow_left' h 2).trans ?_
    rw [← ENNReal.ofReal_pow hs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (pow_le_of_le_one (sq_nonneg _) hη₁ two_ne_zero)
  have hs (z : Base) : ENNReal.ofReal (10000 * (len (B.d B.spatial) (C.onLeaf t z) ^ 2 +
        len B.spatial (C.onLeaf t z) ^ 4) + 12 * d * len B.spatial (C.onLeaf t z) ^ 2) =
      ENNReal.ofReal 10000 * (ENNReal.ofReal (len (B.d B.spatial) (C.onLeaf t z) ^ 2) +
        ENNReal.ofReal (len B.spatial (C.onLeaf t z) ^ 4)) +
          ENNReal.ofReal (12 * d) * ENNReal.ofReal (len B.spatial (C.onLeaf t z) ^ 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity)]
  have hm : Measurable fun z => ENNReal.ofReal (len (B.d B.spatial) (C.onLeaf t z) ^ 2) +
      ENNReal.ofReal (len B.spatial (C.onLeaf t z) ^ 4) :=
    (hM.pow_const 2).ennreal_ofReal.add (ha.pow_const 4).ennreal_ofReal
  simp only [hs]
  rw [lintegral_add_left (hm.const_mul _),lintegral_const_mul _ hm,
    lintegral_add_left (hM.pow_const 2).ennreal_ofReal,
    lintegral_const_mul _ (ha.pow_const 2).ennreal_ofReal]
  refine (add_le_add (mul_le_mul_right (add_le_add h₂ h₃) _) (mul_le_mul_right h₁ _)).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **The flux of the leaf current.** The cut-off flux through the level is of size `η²`. -/
theorem leaf_flux (ht : t ∈ Icc 0 S) {q : X → ℝ} (Q : Cutoff q) {R : ℝ} (hR : 1 ≤ R) {N : ℝ}
    (hN : ∀ z, ‖fderiv ℝ (leafCut q R v) z‖ ≤ N) :
    |∫ y, q (R⁻¹ • y) ^ 2 * C.normalCurrent (C.onLeaf t (v,y))
        ∂ProductDivergence.faceArea (C.leafForm t) v| ≤
      (10000 * (1 + (sobolevFactor Λ ^ (3/2:ℝ)) ^ 2) + 12 * (3 * (N ^ 2 * K))) * η ^ 2 := by
  have F := C.leaf_faceFrame ht v
  have hm := leafCut_smooth Q (R := R) (v := v)
  have hf (j a : Fin 3) := C.leafEntry_smooth (v := v) ht j a
  have hθ (i l j : Fin 3) := C.leafConn_smooth (v := v) ht i l j
  let f : Fin 3 → Fin 3 → Base → ℝ := fun j a y => leafCut q R v y * C.leafEntry t j a y
  have hf' (j a : Fin 3) : ContDiffOn ℝ ∞ (f j a) (half v) := hm.contDiffOn.mul (hf j a)
  let Y : Base → Base := fun y => ∑ i, currentArray (half v) (C.leafFrame t) (C.leafConn t) f i y •
    C.leafFrame t i y
  have hc (z : Base) (hz : z ∈ half v) (i : Fin 3) :
      currentArray (half v) (C.leafFrame t) (C.leafConn t) f i z =
        leafCut q R v z ^ 2 * leafCurrent B i (C.onLeaf t z) :=
    (F.current_mul hm.contDiffOn hf hz i).trans (congrArg _ (C.current_leaf ht hz i))
  have hY : ContDiffOn ℝ ∞ Y (half v) :=
    ContDiffOn.sum fun i _ => (F.currentArray_smooth hθ hf' i).smul (F.smooth i)
  have hz₀ : ∀ z ∈ half v, z ∉ (Metric.closedBall v 2 ×ˢ Metric.closedBall 0 (2*R) : Set Base) →
      Y z = 0 := fun z hz h => Finset.sum_eq_zero fun i _ => by
    rw [hc z hz,leafCut_zero Q hR h,zero_pow two_ne_zero,zero_mul,zero_smul]
  obtain ⟨-,he⟩ := ProductDivergence.divergence_half F.metric (hY.of_le (by simp))
    ((isCompact_closedBall v 2).prod (isCompact_closedBall 0 (2*R))) hz₀ (C.leaf_upper ht v)
  have hy (y : X) : C.leafForm t (v,y) (Y (v,y)) (C.leafNormal t (v,y)) =
      q (R⁻¹ • y) ^ 2 * C.normalCurrent (C.onLeaf t (v,y)) := by
    have hv : ((v,y) : Base) ∈ half v := mk_mem_prod self_mem_Iic (mem_univ _)
    rw [show Y (v,y) = _ from rfl,map_sum,sum_apply,normalCurrent,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_apply,hc _ hv,leafCut_face,leafForm_apply,push_leafFrame,push_normal,
      smul_eq_mul,mul_assoc]
  rw [ProductDivergence.flux] at he
  simp only [hy] at he
  rw [← he]
  have hd : 0 ≤ 3 * (N ^ 2 * K) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (zero_le_one.trans C.one_le))
  have hs : MeasurableSet (half v) := measurableSet_Iic.prod MeasurableSet.univ
  have hae : ∀ᵐ z ∂C.leafVolume t (half v), z ∈ half v := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact ae_restrict_mem hs
  have hb := (enorm_integral_le_lintegral_enorm (μ := C.leafVolume t (half v))
    fun z => Chart.divergenceWithin (C.leafForm t) (half v) Y z).trans
      ((lintegral_mono_ae (hae.mono fun z hz => by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (C.divergence_leaf ht hm (leafCut_sq Q)
          (fun z hz => C.cut_gradient ht hm hN hz) hz))).trans (C.half_integral ht hd))
  rw [Real.enorm_eq_ofReal_abs] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

end Charts

/-- **The leaf side of the flux lemma.** The flux of the cut-off leaf current through every section
is of size `η²` for the section area. The constant is chosen before the data. -/
theorem normal_flux (K Λ : ℝ) (hK : 1 ≤ K) {q : X → ℝ} (Q : Cutoff q) : ∃ c : ℝ, 0 < c ∧
    ∀ (S η : ℝ) (B : Lapse.Data S Λ η) (C : Charts B K) (v s : ℝ) (hs : s ∈ Ioc 0 S) (R : ℝ),
      1 ≤ R → ∀ t ∈ Icc 0 s,
        |∫ y, q (R⁻¹ • y) ^ 2 * C.normalCurrent (C.faceIn v (t,y)) ∂(C.plane v hs).area t| ≤
          c * η ^ 2 := by
  obtain ⟨N,-,hN⟩ := leafCut_slope Q
  have hK₀ := zero_le_one.trans hK
  refine ⟨10000 * (1 + (sobolevFactor Λ ^ (3/2:ℝ)) ^ 2) + 12 * (3 * (N ^ 2 * K)),by positivity,
    fun S η B C v s hs R hR t ht => ?_⟩
  rw [← C.leaf_area hs ht]
  exact C.leaf_flux ⟨ht.1,ht.2.trans hs.2⟩ Q hR (hN hR v)

end Curvature.Optical.FixedFace
