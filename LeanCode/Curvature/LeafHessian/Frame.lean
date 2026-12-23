import Curvature.Connection.Setting.Operators
import Curvature.DivCurl.Components.Norm
import Curvature.Geometry.GlobalChart.Leaf
import Curvature.Green.Laplacian.Hessian
import Curvature.Green.LogLapse.Basic
import Curvature.LeafHessian.Poisson
import Curvature.Measure.Coarea.NullSetting.Optical

/-!
# Second derivatives in an orthonormal frame

For `st:a25-leaf-inverse:hessians`. In an orthonormal frame the intrinsic Hessian has the entries
`e_i e_j u - ∑ A_{ij}^m e_m u`. Its symmetry gives the commutator of two frame derivatives, whose
coefficients are differences of rotation entries, and its trace gives the Laplacian. Therefore
`|∇²u|` and `|d²u|` differ by at most `|A| |du|`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafHessian
open Green (Covector covectorLength pair)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse (Frame)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] {g : BilinearField I M} (F : Frame g)
    {u v : M → ℝ} {x : M}

/-- The derivative `e_i u` along a frame vector. -/
def along (i : Fin 3) (u : M → ℝ) (x : M) : ℝ := mvfderiv I u x (F.e x i)

/-- The size `|d²u|` of the ordered array `(e_i e_j u)`. -/
def second (u : M → ℝ) (x : M) : ℝ := F.secondSize (fun j => mvfderiv I (along F j u)) x

theorem second_eq (u : M → ℝ) (x : M) :
    second F u x = √(∑ i, ∑ j, along F i (along F j u) x ^ 2) := rfl

theorem second_nonneg (u : M → ℝ) (x : M) : 0 ≤ second F u x := Real.sqrt_nonneg _

theorem along_congr (h : u =ᶠ[𝓝 x] v) (i : Fin 3) : along F i u x = along F i v x := by
  have he : mvfderiv I u x = mvfderiv I v x := h.mfderiv_eq («I» := I) (I' := ℝ₀)
  rw [along,along,he]

theorem second_congr (h : u =ᶠ[𝓝 x] v) : second F u x = second F v x := by
  have he (j : Fin 3) : along F j u =ᶠ[𝓝 x] along F j v :=
    h.eventually_nhds.mono fun y hy => along_congr F hy j
  simp only [second_eq,fun i j => along_congr F (he j) i]

theorem along_support (hk : HasCompactSupport u) (i : Fin 3) : HasCompactSupport (along F i u) :=
  hk.mono' ((vector_action_support (V := fun x => F.e x i)).trans inter_subset_left)

theorem along_mul (hu : MDifferentiableAt I ℝ₀ u x) (hv : MDifferentiableAt I ℝ₀ v x)
    (i : Fin 3) : along F i (fun x => u x * v x) x = u x * along F i v x + v x * along F i u x :=
  DFunLike.congr_fun (mvfderiv_mul hu hv) (F.e x i)

theorem along_sum {ι : Type} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, MDifferentiableAt I ℝ₀ (f i) x) (j : Fin 3) :
    along F j (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, along F j (f i) x := by
  have h := HasMFDerivAt.sum fun i hi => (hf i hi).hasMFDerivAt
  have he : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := funext fun x => Finset.sum_apply _ _ _
  rw [he] at h
  let D : ι → TangentSpace I x →L[ℝ] ℝ := fun i => mvfderiv I (f i) x
  have hD : mvfderiv I (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, D i := h.mfderiv
  rw [along,hD,sum_apply]
  rfl

/-- A covector in terms of its values on the frame. -/
theorem covector_expand (q : TangentSpace I x →L[ℝ] ℝ) (w : TangentSpace I x) :
    q w = ∑ m, g x w (F.e x m) * q (F.e x m) := by
  conv_lhs => rw [← (F.e x).sum_repr w,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,smul_eq_mul,← (F.ortho x).coord]
  rfl

variable [IsManifold I ∞ M] (hg : IsRiemannian I g)
include hg

theorem along_smooth (hu : ContMDiff I ℝ₀ ∞ u) (i : Fin 3) : ContMDiff I ℝ₀ ∞ (along F i u) :=
  Coarea.scalar_contMDiff (Coarea.smooth_directional hg.toSmoothMetric
    (Coarea.scalar_of_boundaryless hu) (F.smooth i))

/-- The metric pairing of covectors in the frame. -/
theorem pair_component (q b : Covector M) (x : M) :
    pair g q b x = ∑ i, F.component q i x * F.component b i x := by
  rw [Green.pair_symm hg]
  change b x (Green.sharp g q x) = _
  rw [covector_expand F,Green.lower_sharp hg]
  rfl

theorem length_along (u : M → ℝ) (x : M) :
    covectorLength g (mvfderiv I u) x = √(∑ i, along F i u x ^ 2) := by
  rw [← Real.sqrt_sq (Frame.length_nonneg (g := g) (mvfderiv I u) x),F.length_sq hg]
  rfl

theorem along_le (u : M → ℝ) (i : Fin 3) (x : M) :
    |along F i u x| ≤ covectorLength g (mvfderiv I u) x := F.component_le hg (mvfderiv I u) i x

omit F in
theorem length_differential (u : M → ℝ) :
    covectorLength g (mvfderiv I u) = hg.differentialNorm u :=
  funext fun x => (CoordinateDensity.differentialLength_real g u x).symm.trans
    (GlobalChart.differentialLength_eq hg u x)

omit F in
theorem length_continuous (hu : ContMDiff I ℝ₀ ∞ u) :
    Continuous (covectorLength g (mvfderiv I u)) := by
  rw [length_differential hg]
  exact hg.continuous_differentialNorm (hu.of_le (by simp))

theorem second_continuous (hu : ContMDiff I ℝ₀ ∞ u) : Continuous (second F u) := by
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact (along_smooth F hg (along_smooth F hg hu j) i).continuous.pow 2

section Rotation

theorem rotation_continuous (i m j : Fin 3) : Continuous (F.rotation hg i m j) :=
  (Coarea.scalar_contMDiff (Coarea.smooth_metric_scalar hg.toSmoothMetric
    (hg.toSmoothMetric.smooth_vectorDerivative (chartExtensions_of_smooth contMDiff_id)
      (F.smooth i) (F.smooth j)) (F.smooth m))).continuous

theorem rotationSize_continuous : Continuous (F.rotationSize hg) :=
  Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun m _ =>
    continuous_finsetSum _ fun j _ => (rotation_continuous F hg i m j).pow 2)

theorem rotation_le (i m j : Fin 3) (x : M) : |F.rotation hg i m j x| ≤ F.rotationSize hg x := by
  refine Real.abs_le_sqrt ?_
  refine (Finset.single_le_sum (f := fun j => F.rotation hg i m j x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
  refine (Finset.single_le_sum (f := fun m => ∑ j, F.rotation hg i m j x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ m)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ m, ∑ j, F.rotation hg i m j x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem trace_abs (i : Fin 3) (x : M) : |F.trace hg i x| ≤ 3 * F.rotationSize hg x := by
  rw [F.trace_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
    rotation_le F hg j j i x).trans (le_of_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

/-- The coefficients `A_{ij}^m - A_{ji}^m` of the commutator `[e_i,e_j]`. -/
def bracketEntry (i j m : Fin 3) (x : M) : ℝ := F.rotation hg i m j x - F.rotation hg j m i x

theorem bracketEntry_le (i j m : Fin 3) (x : M) :
    |bracketEntry F hg i j m x| ≤ 2 * F.rotationSize hg x := by
  have h₁ := rotation_le F hg i m j x
  have h₂ := rotation_le F hg j m i x
  exact (abs_sub _ _).trans (by linarith)

/-- The entries `H_{ij} = e_i e_j u - ∑ A_{ij}^m e_m u` of the intrinsic Hessian. -/
theorem hessian_frame (hu : ContMDiff I ℝ₀ ∞ u) (i j : Fin 3) (x : M) :
    Connection.hessian hg.toSmoothMetric u x (F.e x i) (F.e x j) =
      along F i (along F j u) x - ∑ m, F.rotation hg i m j x * along F m u x := by
  have h := Connection.hessian_apply hg.toSmoothMetric (Coarea.scalar_of_boundaryless hu)
    (F.smooth j) x (F.e x i)
  rw [h,covector_expand F (mvfderiv I u x)]
  rfl

/-- The commutator of two frame derivatives. -/
theorem commutator (hu : ContMDiff I ℝ₀ ∞ u) (i j : Fin 3) (x : M) :
    along F i (along F j u) x - along F j (along F i u) x =
      ∑ m, bracketEntry F hg i j m x * along F m u x := by
  have h := Connection.hessian_symm hg.toSmoothMetric (Coarea.scalar_of_boundaryless hu) x
    (F.e x i) (F.e x j)
  rw [hessian_frame F hg hu,hessian_frame F hg hu] at h
  simp only [bracketEntry,sub_mul,Finset.sum_sub_distrib]
  linarith

theorem rotation_term (w : Fin 3 → ℝ) (x : M) :
    √(∑ i, ∑ j, (∑ m, F.rotation hg i m j x * w m) ^ 2) ≤
      F.rotationSize hg x * √(∑ m, w m ^ 2) := by
  rw [Frame.rotationSize,← Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun m j => F.rotation hg i m j x ^ 2),Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The length of the intrinsic Hessian in the frame. -/
theorem hessian_norm (hu : ContMDiff I ℝ₀ ∞ u) (x : M) : Green.LogLapse.P hg u x =
    √(∑ i, ∑ j, Connection.hessian hg.toSmoothMetric u x (F.e x i) (F.e x j) ^ 2) := by
  have h₂ : ContMDiffOn I ℝ₀ 2 u univ :=
    hu.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hs : Green.LogLapse.P hg u x ^ 2 =
      ∑ i, ∑ j, Connection.hessian hg.toSmoothMetric u x (F.e x i) (F.e x j) ^ 2 := by
    rw [Green.LogLapse.P,Green.hessian_tensor hg.toSmoothMetric Initial.basis isOpen_univ h₂
      (mem_univ x),Bochner.tensorNorm_sq,Tensor.metricPair_ortho (b := F.e x)
        (fun i j => F.ortho x i j),Bochner.sum_rank_two]
    simp only [Tensor.components_eq_evaluate,Tensor.ofFormField,Tensor.ofBilinear_apply,sq]
    rfl
  rw [← hs]
  exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm

omit hg [IsManifold I ∞ M] F in
private theorem array_triangle (a b : Fin 3 → Fin 3 → ℝ) :
    √(∑ i, ∑ j, (a i j + b i j) ^ 2) ≤ √(∑ i, ∑ j, a i j ^ 2) + √(∑ i, ∑ j, b i j ^ 2) := by
  have h := DivCurl.arrayNorm_add (fun p : Fin 3 × Fin 3 => a p.1 p.2) fun p => b p.1 p.2
  simpa only [DivCurl.arrayNorm,Fintype.sum_prod_type,Pi.add_apply] using h

/-- The intrinsic Hessian is bounded by the ordered frame derivatives. -/
theorem hessian_le (hu : ContMDiff I ℝ₀ ∞ u) (x : M) : Green.LogLapse.P hg u x ≤
    second F u x + F.rotationSize hg x * covectorLength g (mvfderiv I u) x := by
  rw [hessian_norm F hg hu,length_along F hg]
  simp only [hessian_frame F hg hu,sub_eq_add_neg]
  refine (array_triangle _ _).trans (add_le_add_right ?_ _)
  simp only [neg_sq]
  exact rotation_term F hg (fun m => along F m u x) x

/-- The ordered frame derivatives are bounded by the intrinsic Hessian. -/
theorem second_le (hu : ContMDiff I ℝ₀ ∞ u) (x : M) : second F u x ≤
    Green.LogLapse.P hg u x + F.rotationSize hg x * covectorLength g (mvfderiv I u) x := by
  rw [hessian_norm F hg hu,length_along F hg,second_eq]
  have he (i j : Fin 3) : along F i (along F j u) x =
      Connection.hessian hg.toSmoothMetric u x (F.e x i) (F.e x j) +
        ∑ m, F.rotation hg i m j x * along F m u x := by
    rw [hessian_frame F hg hu,sub_add_cancel]
  simp only [he]
  exact (array_triangle _ _).trans
    (add_le_add_right (rotation_term F hg (fun m => along F m u x) x) _)

end Rotation

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The Laplacian `Δ_g u = ∑ e_i e_i u + c_i e_i u` in the frame. -/
theorem laplacian_frame (hu : ContMDiff I ℝ₀ ∞ u) (x : M) : laplacian hg u x =
    ∑ i, (along F i (along F i u) x + F.trace hg i x * along F i u x) := by
  let B : M → X := fun x => WithLp.toLp 2 fun i => along F i u x
  have hB (i : Fin 3) : ContMDiff I ℝ₀ ∞ fun x => B x i := along_smooth F hg hu i
  have he : gradient I g u = fun x => ∑ i, B x i • F.e x i := by
    funext y
    rw [← (F.e y).sum_repr (gradient I g u y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (F.ortho y).coord]
    exact congrArg (· • F.e y i) (hg.toSmoothMetric.gradient_pairing u y (F.e y i))
  have h := LeafInverse.divergence_frame F hg hB x
  rw [← he] at h
  exact h.trans Finset.sum_add_distrib.symm

/-- A smooth function has its classical differential as weak differential. -/
theorem classical_differential (hu : ContMDiff I ℝ₀ ∞ u) :
    Green.WeakDifferential hg univ u (mvfderiv I u) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  have hs {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M) :
      ContDiffOn ℝ ∞ (u ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ))
  have he {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M) (i : Fin 3) :
      EqOn (fun y => fderiv ℝ (u ∘ χ.symm) y (Sobolev.axis i))
        (fun y => Green.entries χ (mvfderiv I u) y i) χ.target := by
    intro y hy
    have h := mfderiv_comp y (hu.mdifferentiable (by simp) (χ.symm y))
      ((contMDiffAt_symm_of_mem_maximalAtlas hχ hy).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h (Sobolev.axis i)
  have hw {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M) (i : Fin 3) :
      Sobolev.HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [Sobolev.axis i] (u ∘ χ.symm)
        (fun y => Green.entries χ (mvfderiv I u) y i) :=
    Sobolev.HasWeakDeriv.congr (Sobolev.hasWeakDeriv_of_contDiffOn (Ω := ⟨χ.target,χ.open_target⟩)
      ((hs hχ).of_le (by simp)) (Sobolev.axis i)) .rfl
      ((ae_restrict_iff' χ.open_target.measurableSet).mpr (.of_forall (he hχ i)))
  refine ⟨isOpen_univ,fun K _ hK => memLp_one_iff_integrable.mpr
      (hu.continuous.continuousOn.integrableOn_compact hK),
    ⟨fun K _ hK => memLp_one_iff_integrable.mpr
      ((length_continuous hg hu).continuousOn.integrableOn_compact hK),fun χ hχ _ i => ?_⟩,
    fun χ hχ _ i => hw hχ i⟩
  exact (((hs hχ).continuousOn_fderiv_of_isOpen χ.open_target (by simp)).clm_apply
    continuousOn_const |>.congr fun y hy => (he hχ i hy).symm).aestronglyMeasurable
      χ.open_target.measurableSet

end Curvature.LeafHessian
