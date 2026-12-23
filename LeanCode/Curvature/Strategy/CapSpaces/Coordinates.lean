import Curvature.Strategy.CapSpaces.Spaces
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The coordinate cap spaces and a leaf of finite volume

Part 7, `st:fd039-1:cap-spaces`. For the Euclidean metric the measure is `dx`, the lengths are the
Euclidean square sums and the Hessian is the array of second derivatives. The spaces of the
Euclidean metric are therefore the coordinate spaces `E₀` and `E_*` with their norms. For the metric
`e^{-|x|²}I` the volume is finite, and the nonzero pair `(1,0)` lies in both spaces with size zero.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Chart (christoffel gram)
open Sobolev (Domain axis Gradient HasWeakDeriv)
open Restart.Completed

local notation "X" => Domain 3

variable {𝕜 : Type*} [RCLike 𝕜] {v w : X → 𝕜} {p : X → X →L[ℝ] 𝕜}

section Euclidean

theorem euclid_elliptic (x : X) : Elliptic (LeafMetric.euclid.form x) 1 where
  symm := (LeafMetric.euclid.positive x).symm
  one_le := le_rfl
  lower v := by
    change 1⁻¹ * ‖v‖ ^ 2 ≤ ⟪v,v⟫
    rw [real_inner_self_eq_norm_sq,inv_one,one_mul]
  upper v := by
    change ⟪v,v⟫ ≤ 1 * ‖v‖ ^ 2
    rw [real_inner_self_eq_norm_sq,one_mul]

/-- The Euclidean metric satisfies the hypotheses of the comparison with factor one. -/
theorem euclid_slice : SliceMetric LeafMetric.euclid.form 1 0 where
  smooth := LeafMetric.euclid.smooth
  elliptic := euclid_elliptic
  nonneg := le_rfl
  slope := by
    have h (x : X) : arr₃ (fderiv ℝ LeafMetric.euclid.form x) = 0 := by
      have : fderiv ℝ LeafMetric.euclid.form x = 0 := fderiv_const_apply _
      rw [this]
      rfl
    simp only [h]
    rw [eLpNorm_zero']
    exact zero_le

theorem euclid_measure : LeafMetric.euclid.measure = volume := by
  have h₁ := leafVolume_le (G := LeafMetric.euclid.form) euclid_elliptic
  have h₂ := le_leafVolume (G := LeafMetric.euclid.form) euclid_elliptic
  rw [Real.one_rpow,ENNReal.ofReal_one,one_smul] at h₁ h₂
  exact le_antisymm h₁ h₂

theorem euclid_christoffel (x : X) : christoffel LeafMetric.euclid.form x = 0 := by
  have h := christoffel_array LeafMetric.euclid.positiveOn.toIsMetricOn (mem_univ x)
    (euclid_elliptic x)
  have hd : arr₃ (fderiv ℝ LeafMetric.euclid.form x) = 0 := by
    have : fderiv ℝ LeafMetric.euclid.form x = 0 := fderiv_const_apply _
    rw [this]
    rfl
  rw [hd,norm_zero,mul_zero] at h
  rw [← cov₂_arr (christoffel LeafMetric.euclid.form x),
    norm_eq_zero.mp (h.antisymm (norm_nonneg _)),map_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem euclid_length (x : X) (U : X →L[ℝ] E) :
    length (LeafMetric.euclid.form x) U = ‖arr U‖ := by
  obtain ⟨h₁,h₂⟩ := (euclid_elliptic x).length_bounds U
  rw [Real.sqrt_one,one_mul] at h₁ h₂
  exact h₂.antisymm h₁

theorem euclid_length₂ (x : X) (A : X →L[ℝ] X →L[ℝ] E) :
    length₂ (LeafMetric.euclid.form x) A = ‖arr₂ A‖ := by
  obtain ⟨h₁,h₂⟩ := (euclid_elliptic x).length₂_bounds A
  rw [one_mul] at h₁ h₂
  exact h₂.antisymm h₁

theorem euclid_size₁ (p : X → X →L[ℝ] 𝕜) :
    size₁ LeafMetric.euclid p = eLpNorm (fun x => arr (p x)) 2 volume := by
  simp only [size₁,euclid_length,euclid_measure]
  exact eLpNorm_norm _

theorem euclid_size₂ (A : X → X →L[ℝ] X →L[ℝ] 𝕜) :
    size₂ LeafMetric.euclid A = eLpNorm (fun x => arr₂ (A x)) 2 volume := by
  simp only [size₂,euclid_length₂,euclid_measure]
  exact eLpNorm_norm _

/-- For the Euclidean metric the Hessian is the array of second weak derivatives. -/
theorem euclid_hessian {A : X → X →L[ℝ] X →L[ℝ] 𝕜} (hp : HasDifferential v p) :
    HasHessian LeafMetric.euclid p A ↔
      ∀ i j, HasWeakDeriv volume ⊤ [axis i,axis j] v fun x => A x (axis i) (axis j) := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [euclid_christoffel,zero_apply,map_zero,add_zero]
  exact ⟨fun h => ((hp j).append h).perm (List.Perm.swap _ _ _),
    fun h => (hp j).of_append (h.perm (List.Perm.swap _ _ _))⟩

/-- A field of arrays of first weak derivatives. -/
theorem differential_array {p : X → Gradient 3 𝕜} : HasDifferential v (fun x => cov (p x)) ↔
    ∀ i, HasWeakDeriv volume ⊤ [axis i] v fun x => p x i := by
  simp only [HasDifferential,cov_axis]

/-- The coordinate space `H = {f ∈ L⁶(dx) : D_xf ∈ L²(dx)}`. -/
theorem isFirst_euclid : IsFirst LeafMetric.euclid v ↔ MemLp v 6 volume ∧
    ∃ p : X → Gradient 3 𝕜, (∀ i, HasWeakDeriv volume ⊤ [axis i] v fun x => p x i) ∧
      MemLp p 2 volume := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    rw [euclid_measure] at h₁
    rw [euclid_size₁] at h₃
    exact ⟨h₁,_,fun i => differential_spec h₂ i,((arrE 3 𝕜).continuous.comp_aestronglyMeasurable
      (differential_spec h₂).measurable),h₃⟩
  · rintro ⟨h₁,p,h₂,h₃⟩
    have h := differential_array.mpr h₂
    refine ⟨by rwa [euclid_measure],⟨_,h⟩,?_⟩
    rw [size₁_congr h.eq,euclid_size₁]
    simp only [arr_cov]
    exact h₃.2

/-- The condition `D_x²v ∈ L²(dx)`. -/
theorem isSecond_euclid (hv : IsFirst LeafMetric.euclid v) : IsSecond LeafMetric.euclid v ↔
    ∃ P : X → Gradient 3 (Gradient 3 𝕜),
      (∀ i j, HasWeakDeriv volume ⊤ [axis i,axis j] v fun x => P x i j) ∧ MemLp P 2 volume := by
  have hd := differential_spec hv.weak
  constructor
  · intro h
    have h₃ := h.square
    rw [euclid_size₂] at h₃
    exact ⟨_,fun i j => (euclid_hessian hd).mp (hessian_spec h.weak) i j,
      (arrE₂ 3 𝕜).continuous.comp_aestronglyMeasurable (hessian_measurable hv h),h₃⟩
  · rintro ⟨P,h₂,h₃⟩
    have h : HasHessian LeafMetric.euclid (differential v) fun x => cov₂ (P x) :=
      (euclid_hessian hd).mpr fun i j => by simpa only [cov₂_axis,cov_axis] using h₂ i j
    refine ⟨⟨_,h⟩,?_⟩
    rw [size₂_congr (h.eq hd).2,euclid_size₂]
    simp only [arr₂_cov]
    exact h₃.2

/-- The space `E₀ = H × L²(dx)`. -/
theorem mem_first_euclid {u : Pair 𝕜} : u ∈ firstSpace 𝕜 LeafMetric.euclid ↔
    (MemLp u.1 6 volume ∧ ∃ p : X → Gradient 3 𝕜,
      (∀ i, HasWeakDeriv volume ⊤ [axis i] u.1 fun x => p x i) ∧ MemLp p 2 volume) ∧
        MemLp u.2 2 volume := by
  change IsFirst _ _ ∧ MemLp _ _ _ ↔ _
  rw [isFirst_euclid,euclid_measure]

/-- The space `E_* = {(v,w) ∈ H × H : D_x²v ∈ L²(dx)}`. -/
theorem mem_graph_euclid {u : Pair 𝕜} : u ∈ graphSpace 𝕜 LeafMetric.euclid ↔
    (MemLp u.1 6 volume ∧ ∃ p : X → Gradient 3 𝕜,
      (∀ i, HasWeakDeriv volume ⊤ [axis i] u.1 fun x => p x i) ∧ MemLp p 2 volume) ∧
    (MemLp u.2 6 volume ∧ ∃ q : X → Gradient 3 𝕜,
      (∀ i, HasWeakDeriv volume ⊤ [axis i] u.2 fun x => q x i) ∧ MemLp q 2 volume) ∧
    ∃ P : X → Gradient 3 (Gradient 3 𝕜),
      (∀ i j, HasWeakDeriv volume ⊤ [axis i,axis j] u.1 fun x => P x i j) ∧ MemLp P 2 volume := by
  rw [← isFirst_euclid,← isFirst_euclid]
  exact ⟨fun h => ⟨h.1,h.2.1,(isSecond_euclid h.1).mp h.2.2⟩,
    fun h => ⟨h.1,h.2.1,(isSecond_euclid h.1).mpr h.2.2⟩⟩

theorem size₁_euclid {p : X → Gradient 3 𝕜}
    (hp : ∀ i, HasWeakDeriv volume ⊤ [axis i] v fun x => p x i) :
    size₁ LeafMetric.euclid (differential v) = eLpNorm p 2 volume := by
  rw [size₁_congr (differential_array.mpr hp).eq,euclid_size₁]
  simp only [arr_cov]

/-- The norm `N₀(v,w) = ‖D_xv‖_{L²(dx)} + ‖w‖_{L²(dx)}`. -/
theorem norm_first_euclid (u : CapFirst 𝕜 LeafMetric.euclid) {p : X → Gradient 3 𝕜}
    (hp : ∀ i, HasWeakDeriv volume ⊤ [axis i] u.1.1 fun x => p x i) :
    ENNReal.ofReal ‖u‖ = eLpNorm p 2 volume + eLpNorm u.1.2 2 volume := by
  rw [CapFirst.norm_eq,firstSize,euclid_measure,size₁_euclid hp]

/-- The norm `N_*(v,w) = ‖D_x²v‖_{L²(dx)} + ‖D_xw‖_{L²(dx)} + η‖D_xv‖_{L²(dx)}`. -/
theorem norm_graph_euclid {η : Ioc (0:ℝ) 1} (u : CapGraph 𝕜 η LeafMetric.euclid)
    {p q : X → Gradient 3 𝕜} {P : X → Gradient 3 (Gradient 3 𝕜)}
    (hp : ∀ i, HasWeakDeriv volume ⊤ [axis i] u.1.1 fun x => p x i)
    (hq : ∀ i, HasWeakDeriv volume ⊤ [axis i] u.1.2 fun x => q x i)
    (hP : ∀ i j, HasWeakDeriv volume ⊤ [axis i,axis j] u.1.1 fun x => P x i j) :
    ENNReal.ofReal ‖u‖ =
      eLpNorm P 2 volume + eLpNorm q 2 volume + ENNReal.ofReal η * eLpNorm p 2 volume := by
  have hd := differential_spec ⟨_,differential_array.mpr hp⟩
  have h : HasHessian LeafMetric.euclid (differential u.1.1) fun x => cov₂ (P x) :=
    (euclid_hessian hd).mpr fun i j => by simpa only [cov₂_axis,cov_axis] using hP i j
  rw [CapGraph.norm_eq,graphSize,size₁_euclid hp,size₁_euclid hq,size₂_congr (h.eq hd).2,
    euclid_size₂]
  simp only [arr₂_cov]

end Euclidean

section Gaussian

/-- The metric `e^{-|x|²}I`. -/
def gaussian : LeafMetric where
  form x := Real.exp (-‖x‖ ^ 2) • innerSL ℝ
  smooth := (Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg).smul contDiff_const
  positive x := ⟨fun u v => by
      change Real.exp _ * ⟪u,v⟫ = Real.exp _ * ⟪v,u⟫
      rw [real_inner_comm],fun v hv => mul_pos (Real.exp_pos _) (real_inner_self_pos.mpr hv)⟩

/-- The density of the measure is `e^{-3|x|²/2}`. -/
theorem gaussian_density (x : X) : density (gaussian.form x) = Real.exp (-(3/2) * ‖x‖ ^ 2) := by
  have hg : gram (gaussian.form x) (axes 3) =
      Real.exp (-‖x‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    rw [Chart.gram_apply,Matrix.smul_apply,Matrix.one_apply,axes_apply,axes_apply]
    change Real.exp _ * ⟪(axis i : X),axis j⟫ = Real.exp _ * _
    simp [axis,EuclideanSpace.inner_single_left]
  have he : density (gaussian.form x) = √|(gram (gaussian.form x) (axes 3)).det| := rfl
  rw [he,hg,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,← Real.exp_nat_mul,
    abs_of_pos (Real.exp_pos _),← Real.exp_half]
  congr 1
  push_cast
  ring

instance gaussian_finite : IsFiniteMeasure gaussian.measure := by
  have h : Integrable (fun x : X => density (gaussian.form x)) volume := by
    simp only [gaussian_density]
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := X) (b := (3/2:ℂ))
      (by norm_num) 0 0).norm
    refine h.congr (.of_forall fun x => ?_)
    simp only [Complex.norm_exp]
    congr 1
    norm_num [← Complex.ofReal_pow]
  exact isFiniteMeasure_withDensity_ofReal h.2

theorem const_differential (c : 𝕜) : HasDifferential (fun _ : X => c) 0 := by
  have h := HasDifferential.of_smooth (v := fun _ : X => c) contDiff_const
  rwa [fderiv_fun_const] at h

/-- For a metric of finite volume the sizes need not be definite. The nonzero pair `(1,0)` belongs
to both spaces of `e^{-|x|²}I` and has size zero in both. -/
theorem gaussian_degenerate (𝕜 : Type*) [RCLike 𝕜] (η : ℝ) : ∃ u : Pair 𝕜, u ≠ 0 ∧
    (u.1 : X → 𝕜) =ᵐ[volume] (fun _ => 1) ∧ (u.2 : X → 𝕜) =ᵐ[volume] 0 ∧
      u ∈ firstSpace 𝕜 gaussian ∧ u ∈ graphSpace 𝕜 gaussian ∧
        firstSize gaussian u = 0 ∧ graphSize η gaussian u = 0 := by
  have h₁ : ((AEEqFun.const X (1:𝕜) : X →ₘ[volume] 𝕜) : X → 𝕜) =ᵐ[volume] fun _ => 1 :=
    AEEqFun.coeFn_const _ _
  have h₂ : ((0 : X →ₘ[volume] 𝕜) : X → 𝕜) =ᵐ[volume] 0 := AEEqFun.coeFn_zero
  have hd := (const_differential (1:𝕜)).congr h₁.symm .rfl
  have hz := HasDifferential.zero.congr h₂.symm .rfl
  have hh := HasHessian.eq (G := gaussian) hd .zero
  have s₁ := (size₁_congr (G := gaussian) hd.eq).trans size₁_zero
  have s₂ := (size₁_congr (G := gaussian) hz.eq).trans size₁_zero
  have s₃ := (size₂_congr (G := gaussian) hh.2).trans size₂_zero
  have f₁ : IsFirst gaussian (AEEqFun.const X (1:𝕜) : X →ₘ[volume] 𝕜) :=
    ⟨(memLp_const _).ae_eq (gaussian.measure_ac.ae_le h₁.symm),⟨_,hd⟩,s₁ ▸ ENNReal.zero_lt_top⟩
  have f₂ : IsFirst gaussian ((0 : X →ₘ[volume] 𝕜) : X → 𝕜) := isFirst_zero.congr h₂.symm
  have m₂ : ((0 : X →ₘ[volume] 𝕜) : X → 𝕜) =ᵐ[gaussian.measure] 0 := gaussian.measure_ac.ae_le h₂
  refine ⟨(AEEqFun.const X 1,0),fun h => ?_,h₁,h₂,⟨f₁,MemLp.zero.ae_eq m₂.symm⟩,
    ⟨f₁,f₂,⟨_,hh.1⟩,s₃ ▸ ENNReal.zero_lt_top⟩,?_,?_⟩
  · have h' : (AEEqFun.const X (1:𝕜) : X →ₘ[volume] 𝕜) = 0 := congrArg Prod.fst h
    rw [h'] at h₁
    obtain ⟨x,hx⟩ := (h₂.symm.trans h₁).exists
    exact zero_ne_one hx
  · rw [firstSize,s₁,eLpNorm_congr_ae m₂,eLpNorm_zero,add_zero]
  · rw [graphSize,s₁,s₂,s₃,mul_zero,add_zero,add_zero]

end Gaussian

end Curvature.Strategy.CapSpaces
