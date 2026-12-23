import Curvature.Aggregation.SpectralSum.Density
import Curvature.Initial.ConnectionTrace.Array
import Curvature.Strategy.PrefixAlignment.CapMetric

/-!
# The gradient of the density on the faces

For Lemma `st:fd147-1:tensor-annuli`, step 1. The cap metric lemma bounds the first two orders of
Cartesian derivatives of the initial metric in `L²(dx)` by the size `ε` of the input. These entries
are regarded as scalars on every later slice, where `dμ_t = ρ dx`, so the slice trace bounds them
by `Cε` on the faces. Since `ρ(t,x) = ρ(0,x)`, the derivative of the determinant along coordinate
lines gives `∂_vρ = ρ tr(g₀⁻¹∂_vg₀)/2`, and `∇ρ` has the same bound on the faces.
-/

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Matrix Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SignedPrefix

open Angular (Space Sphere)
open AngularCutoff.Rotation (arrayD arrayL2 component_le)
open AngularCutoff.Rotation.FrameChart (metricD)
open Optical.Buffer (SliceFrame)
open Sobolev (axis)
open SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {x : ℝ × Space} {t : ℝ}

/-- `‖f‖_{L²(aμ)} = √a‖f‖_{L²(μ)}`. -/
theorem norm_smul_two {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Y → ℝ) {a : ℝ}
    (ha : 0 < a) : eLpNorm f 2 (ENNReal.ofReal a • μ) = ENNReal.ofReal (√a) * eLpNorm f 2 μ := by
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,smul_eq_mul]
  congr 1
  rw [Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_pos ha]
  norm_num

/-- `‖f‖_{2,t} ≤ K‖f‖_{L²(dx)}`. -/
theorem slice_norm_le (ht : t ∈ Icc 0 S) (f : Space → ℝ) :
    eLpNorm f 2 (X.sliceMeasure t) ≤ ENNReal.ofReal C.K * eLpNorm f 2 volume := by
  have hK : 0 < C.K := zero_lt_one.trans_le C.one_le_K
  have h1 : X.sliceMeasure t ≤ ENNReal.ofReal (C.K ^ 2) • volume := by
    rw [X.slice_density ht,← withDensity_const]
    exact withDensity_mono (.of_forall fun x =>
      ENNReal.ofReal_le_ofReal (X.rho_bounds (x := (t,x)) ht).2)
  refine (eLpNorm_mono_measure f h1).trans_eq ?_
  rw [norm_smul_two volume f (pow_pos hK 2),Real.sqrt_sq hK.le]

/-- `|∇f| ≤ K(∑_j|∂_jf|²)^{1/2}`. -/
theorem gradLength_cartesian (hx : x.1 ∈ Icc 0 S) (f : ℝ × Space → ℝ) :
    X.opticalSlab.gradLength f x ≤ C.K * √(∑ j, spaceD f x (unitVec j) ^ 2) := by
  have hK := C.one_le_K
  have hK0 : 0 < C.K := zero_lt_one.trans_le hK
  set V : Space := X.datum.slab.grad x f with hV
  set Q := √(∑ j, spaceD f x (unitVec j) ^ 2) with hQ
  have hL : 0 ≤ X.opticalSlab.gradLength f x := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have h1 : X.opticalSlab.gradLength f x ^ 2 = X.datum.slab.slice x V V :=
    Real.sq_sqrt (Optical.PhaseSlab.slice_nonneg (D := X.datum.slab) hx _)
  have h2 : X.datum.slab.slice x V V = ∑ j, V j * spaceD f x (unitVec j) := by
    rw [X.slope_pair hx f V]
    conv_lhs => rw [← sum_unitVec V]
    simp only [map_sum,map_smul,smul_eq_mul]
  have h3 : (∑ j, V j * spaceD f x (unitVec j)) ^ 2 ≤ ‖V‖ ^ 2 * Q ^ 2 := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    rw [EuclideanSpace.real_norm_sq_eq,hQ,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h4 : ‖V‖ ^ 2 ≤ C.K * X.opticalSlab.gradLength f x ^ 2 := by
    have h5 := (X.compared x hx V).1
    rw [← h1,inv_mul_le_iff₀ hK0] at h5
    exact h5
  rcases hL.eq_or_lt with h | h
  · rw [← h]
    positivity
  · have h6 : X.opticalSlab.gradLength f x ^ 2 * X.opticalSlab.gradLength f x ^ 2 ≤
        C.K * Q ^ 2 * X.opticalSlab.gradLength f x ^ 2 := by
      rw [← sq,h1,h2]
      refine h3.trans ((mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans_eq ?_)
      rw [h1,h2]
      ring
    have h7 := le_of_mul_le_mul_right h6 (by positivity)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact le_self_pow₀ hK two_ne_zero

/-- The first derivatives of the entries of the initial metric. -/
def capEntry (I : Fin 3 × Fin 3 × Fin 3) (x : Space) : ℝ := metricD (X.datum.slab.h 0) I x

theorem initial_entry (i j : Fin 3) : ContDiff ℝ ∞ fun y => X.metricMatrix (0,y) i j :=
  (SmoothAmp.of_space (X.entry_contDiff i j)).slice (left_mem_Icc.mpr X.datum.pos.le)
    ⟨EuclideanSpace.single 0 1,by simp⟩

theorem capEntry_eq (I : Fin 3 × Fin 3 × Fin 3) (x : Space) :
    X.capEntry I x = fderiv ℝ (fun y => X.metricMatrix (0,y) I.2.1 I.2.2) x (unitVec I.1) := by
  have h : (fun y => X.metricMatrix (0,y) I.2.1 I.2.2) =
      fun y => X.datum.slab.h 0 y (axis I.2.1) (axis I.2.2) :=
    funext fun y => X.metricMatrix_apply (0,y) _ _
  rw [h]
  rfl

theorem capEntry_smooth (I : Fin 3 × Fin 3 × Fin 3) : ContDiff ℝ ∞ (X.capEntry I) := by
  have h : X.capEntry I = fun x =>
      fderiv ℝ (fun y => X.metricMatrix (0,y) I.2.1 I.2.2) x (unitVec I.1) :=
    funext (X.capEntry_eq I)
  rw [h]
  exact ((X.initial_entry I.2.1 I.2.2).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The entries of `D_xg₀` are `O(ε)` on the faces of the slab. -/
theorem capEntry_own (I : Fin 3 × Fin 3 × Fin 3) : X.Own (fun x _ => X.capEntry I x.2)
    (128 * C.K ^ 3 * (C.K ^ 2 * (100 * p.W.C * X.inputSize))) := by
  have hK := C.one_le_K
  have hK0 : 0 < C.K := zero_lt_one.trans_le hK
  have hW : 0 < p.W.C := zero_lt_one.trans_le p.W.ge_one
  have hε : 0 ≤ X.inputSize := ENNReal.toReal_nonneg
  have hs := (X.capEntry_smooth I).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Space))
  refine X.own_trace (f := fun x => X.capEntry I x.2) hs.contDiffOn (by positivity) fun t ht => ?_
  have H := Strategy.Provisional.cap_row X.signedCap (G := X.datum.slab.h 0) X.initial_fields.1
  rw [X.inputSize_spec.2.2.2] at H
  have h1 : eLpNorm (fun x => X.capEntry I x) 2 (X.sliceMeasure t) ≤
      ENNReal.ofReal (C.K ^ 2) * arrayL2 (metricD (X.datum.slab.h 0)) := by
    refine (X.slice_norm_le ht _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (component_le (metricD (X.datum.slab.h 0)) I))
    exact le_self_pow₀ hK two_ne_zero
  have h2 : eLpNorm (fun x => X.opticalSlab.gradLength (fun x => X.capEntry I x.2) (t,x)) 2
      (X.sliceMeasure t) ≤
        ENNReal.ofReal (C.K ^ 2) * arrayL2 (arrayD (metricD (X.datum.slab.h 0))) := by
    refine (X.slice_norm_le ht _).trans ?_
    rw [sq,ENNReal.ofReal_mul hK0.le,mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
    rw [Real.norm_of_nonneg (show 0 ≤ X.opticalSlab.gradLength (fun x => X.capEntry I x.2) (t,x)
      from Real.sqrt_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (X.gradLength_cartesian (x := (t,x)) ht _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK0.le)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => ?_
    exact Finset.single_le_sum (f := fun J => arrayD (metricD (X.datum.slab.h 0)) (j,J) x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (le_add_self.trans H)

/-- `∂_vρ = ρ tr(g₀⁻¹∂_vg₀)/2`. -/
theorem rho_slope (hx : x.1 ∈ Icc 0 S) (v : Space) : spaceD X.rho x v =
    ∑ a, ∑ b, ∑ i, (1/2 * X.rho x * (X.metricMatrix (0,x.2))⁻¹ a b * v i) *
      X.capEntry (i,b,a) x.2 := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr X.datum.pos.le
  have h1 : (fun y => X.rho (x.1,y)) = fun y => X.rho (0,y) := funext (X.rho_initial hx)
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    fderiv ℝ (fun y => X.metricMatrix (0,y) i j) x.2 v
  have hl : HasDerivAt (fun s : ℝ => x.2 + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x.2
  have hz : x.2 + (0:ℝ) • v = x.2 := by rw [zero_smul,add_zero]
  have h2 (i j : Fin 3) : HasDerivAt (fun s : ℝ => X.metricMatrix (0,x.2 + s • v) i j)
      (-2 * (-(1/2)) * Q i j) 0 := by
    have h3 : HasFDerivAt (fun y => X.metricMatrix (0,y) i j)
        (fderiv ℝ (fun y => X.metricMatrix (0,y) i j) x.2) (x.2 + (0:ℝ) • v) := by
      rw [hz]
      exact ((X.initial_entry i j).differentiable (by simp) _).hasFDerivAt
    have h4 := h3.comp_hasDerivAt (0:ℝ) hl
    have h5 : -2 * (-(1/2)) * Q i j = fderiv ℝ (fun y => X.metricMatrix (0,y) i j) x.2 v := by
      change -2 * (-(1/2)) * fderiv ℝ (fun y => X.metricMatrix (0,y) i j) x.2 v = _
      ring
    rw [h5]
    exact h4
  have h6 := NormalFoliation.density_derivative (A := fun s => X.metricMatrix (0,x.2 + s • v))
    (K := Q) (t := 0) (a := -(1/2)) (X.metric_det_pos h0) h2
  have h7 : HasDerivAt (fun s : ℝ => X.rho (0,x.2 + s • v)) (spaceD X.rho x v) 0 := by
    have hr : ContDiff ℝ ∞ fun y => X.rho (0,y) :=
      (SmoothAmp.of_space X.rho_smooth).slice h0 ⟨EuclideanSpace.single 0 1,by simp⟩
    have h8 : HasFDerivAt (fun y => X.rho (0,y)) (spaceD X.rho x) (x.2 + (0:ℝ) • v) := by
      rw [hz,spaceD,h1]
      exact (hr.differentiable (by simp) _).hasFDerivAt
    exact h8.comp_hasDerivAt (0:ℝ) hl
  rw [h7.unique h6]
  dsimp only
  rw [hz,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  have h9 (b a : Fin 3) : Q b a = ∑ i, v i * X.capEntry (i,b,a) x.2 := by
    change fderiv ℝ (fun y => X.metricMatrix (0,y) b a) x.2 v = _
    conv_lhs => rw [← sum_unitVec v]
    simp only [map_sum,map_smul,smul_eq_mul,X.capEntry_eq]
  have h10 : √(X.metricMatrix (0,x.2)).det = X.rho x := (X.rho_initial hx x.2).symm
  rw [h10,neg_neg,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h9,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem inverse_smooth (a b : Fin 3) :
    ContDiff ℝ ∞ fun y => (X.metricMatrix (0,y))⁻¹ a b :=
  contDiffOn_univ.mp ((MetricWeights.metric_on (X.datum.slab.riemannian 0
    (left_mem_Icc.mpr X.datum.pos.le))).smooth_inverse_entry
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis a b)

theorem inverse_le (a b : Fin 3) (y : Space) : |(X.metricMatrix (0,y))⁻¹ a b| ≤ C.K :=
  (Initial.ConnectionTrace.matrix_entry _ a b).trans (MetricWeights.matrix_bounds
    (X.datum.slab.riemannian 0 (left_mem_Icc.mpr X.datum.pos.le)) C.one_le_K
      (fun z v => X.compared (0,z) (left_mem_Icc.mpr X.datum.pos.le) v) y).2.2.2

/-- The Cartesian components of the frame vectors are bounded by `K`. -/
theorem frame_le (F : SliceFrame X.datum.slab) (hx : x.1 ∈ Icc 0 S) (k i : Fin 3) :
    |F.E k x i| ≤ C.K := by
  have hK := C.one_le_K
  have hK0 : 0 < C.K := zero_lt_one.trans_le hK
  have h1 := (X.compared x hx (F.E k x)).1
  have h2 : X.datum.slab.slice x (F.E k x) (F.E k x) = 1 :=
    (F.ortho x hx k k).trans (if_pos rfl)
  rw [h2,inv_mul_le_iff₀ hK0,mul_one] at h1
  have h3 : |F.E k x i| ≤ ‖F.E k x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (F.E k x) i
  refine h3.trans (le_of_sq_le_sq (h1.trans ?_) hK0.le)
  exact le_self_pow₀ hK two_ne_zero

/-- The constant in the bound for the gradient of the density. -/
def densityConstant (C : PrefixChoices p) : ℝ := 172800 * C.K ^ 9 * p.W.C

theorem densityConstant_nonneg : 0 ≤ densityConstant C := by
  have hK0 : 0 < C.K := zero_lt_one.trans_le C.one_le_K
  have hW : 0 < p.W.C := zero_lt_one.trans_le p.W.ge_one
  rw [densityConstant]
  positivity

/-- The derivatives of the density along the frame are `O(ε)` on the faces. -/
theorem rho_own (F : SliceFrame X.datum.slab) (k : Fin 3) :
    X.Own (fun x _ => spaceD X.rho x (F.E k x)) (densityConstant C * X.inputSize) := by
  have hK := C.one_le_K
  have hK0 : 0 < C.K := zero_lt_one.trans_le hK
  have hc (i : Fin 3) : ContDiffOn ℝ ∞ (fun x => F.E k x i) (closedSlab S) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp_contDiffOn (X.frame_contDiff F k)
  have h (a b i : Fin 3) := (X.capEntry_own (i,b,a)).mul
    (a := fun x _ => 1/2 * X.rho x * (X.metricMatrix (0,x.2))⁻¹ a b * F.E k x i)
    (A := 1/2 * C.K ^ 2 * C.K * C.K)
    (.of_space (((contDiffOn_const.mul X.rho_smooth).mul
      ((X.inverse_smooth a b).comp contDiff_snd).contDiffOn).mul (hc i)))
    (by positivity) fun x hx θ => by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_of_pos (X.rho_pos hx)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (X.rho_bounds hx).2 (by norm_num))
        (X.inverse_le a b x.2) (abs_nonneg _) (by positivity)) (X.frame_le F hx k i)
          (abs_nonneg _) (by positivity)
  have H := Own.sum Finset.univ fun a _ => Own.sum Finset.univ fun b _ =>
    Own.sum Finset.univ fun i _ => h a b i
  refine (H.congr fun x hx θ => X.rho_slope hx (F.E k x)).mono (le_of_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,densityConstant]
  push_cast
  ring

end Curvature.Aggregation.SignedPrefix
