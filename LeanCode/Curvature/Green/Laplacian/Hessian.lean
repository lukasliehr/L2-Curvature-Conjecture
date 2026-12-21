import Curvature.Green.Laplacian.Gradient

/-!
# The C² Hessian in the tensor convention

Compute the actual first covariant derivative of the scalar tensor
on the preferred frame. Identifying that covector intrinsically gives
its entries in a fixed chart near the point. Its covariant derivative
is then the lowered derivative of the gradient, in every frame.

See `st:green:conventions`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Green

open Atlas Chart
open Harmonic (X laplacian)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {χ : OpenPartialHomeomorph M X} {p : M} {f : M → ℝ} {U : Set M}
    {g : BilinearField I M} [Fintype ι] [DecidableEq ι]

omit [IsManifold I ∞ M] in
private theorem df_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hf : MDifferentiableAt I R f p) (v : X) :
    fderiv ℝ (f ∘ χ.symm) (χ p) v = mvfderiv I f p ((differential hχ hp).symm v) := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq hf hi (χ.left_inv hp)
  rw [mfderiv_eq_fderiv,χ.left_inv hp] at he
  exact DFunLike.congr_fun he v

theorem df_tensor (hg : SmoothMetric I g) (b : Basis ι ℝ X)
    (hf : MDifferentiableAt I R f p) :
    Tensor.oneFormEquiv _ (Bochner.dfTensor b hg f p) = (mvfderiv I f p).toLinearMap := by
  let χ := chartAt X p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source X p
  apply (Tensor.preferred b p).ext
  intro i
  let J : Fin 1 → ι := fun _ => i
  have he : Tensor.inChart b χ (Tensor.scalar X f) Fin.elim0 (Fin.tail J) =ᶠ[𝓝 (χ p)]
      f ∘ χ.symm :=
    (χ.open_target.eventually_mem (χ.map_source hp)).mono fun _ hy =>
      Tensor.inChart_scalar b hχ f _ _ hy
  have hc := Tensor.oneForm_component (Tensor.preferred b p) (Bochner.dfTensor b hg f p)
    Fin.elim0 J
  change Tensor.oneFormEquiv _ _ (Tensor.preferred b p (J 0)) = _
  rw [← hc,Bochner.dfTensor,Tensor.covariantDerivative,LinearEquiv.apply_symm_apply]
  change Tensor.covarAt b g χ _ (χ p) (b (J 0)) Fin.elim0 (Fin.tail J) = _
  rw [Tensor.covarAt_apply,he.fderiv_eq (𝕜 := ℝ)]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,sub_zero]
  exact df_chart hχ hp hf _

theorem df_inChart (hg : SmoothMetric I g) (b : Basis ι ℝ X)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hf : MDifferentiableAt I R f p) (J : Fin 1 → ι) :
    Tensor.inChart b χ (Bochner.dfTensor b hg f) Fin.elim0 J (χ p) =
      fderiv ℝ (f ∘ χ.symm) (χ p) (b (J 0)) := by
  rw [Tensor.inChart_apply b hχ hp,Tensor.oneForm_component,df_tensor hg b hf]
  exact (df_chart hχ hp hf _).symm

private theorem expand (b : Basis ι ℝ X) (α : Lin X ℝ) (u : X) :
    ∑ i, b.dualBasis i u * α (b i) = α u := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply]

theorem hessian_preferred (hg : SmoothMetric I g) (b : Basis ι ℝ X)
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U) (J : Fin 2 → ι) :
    let χ := chartAt X p
    Tensor.components (Tensor.preferred b p) 0 2 (Tensor.hessian b hg f p) (Fin.elim0,J) =
      scalarHessian (coefficients χ g) (f ∘ χ.symm) (χ p) (b (J 0)) (b (J 1)) := by
  intro χ
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source X p
  have hx : χ p ∈ χ.target ∩ χ.symm ⁻¹' U :=
    ⟨χ.map_source hp,by rw [mem_preimage,χ.left_inv hp]; exact hu⟩
  have ht := χ.isOpen_inter_preimage_symm ho
  have he (Q : Fin 1 → ι) : Tensor.inChart b χ (Bochner.dfTensor b hg f) Fin.elim0 Q =ᶠ[𝓝 (χ p)]
      fun y => fderiv ℝ (f ∘ χ.symm) y (b (Q 0)) := by
    filter_upwards [ht.mem_nhds hx] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy.1
    have hu' : q ∈ U := by
      have hh : χ.symm (χ q) ∈ U := hy.2
      rwa [χ.left_inv hq] at hh
    exact df_inChart hg b hχ hq ((hf.contMDiffAt (ho.mem_nhds hu')).mdifferentiableAt (by simp)) Q
  have hd := ((((scalar_coords₂ hχ hf).fderiv_of_isOpen ht (m := 1) (by norm_num)).contDiffAt
    (ht.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hD := (hasFDerivAt_eval hd (b (Fin.tail J 0))).fderiv
  rw [Tensor.hessian,Tensor.covariantDerivative,LinearEquiv.apply_symm_apply]
  change Tensor.covarAt b g χ (Bochner.dfTensor b hg f) (χ p) (b (J 0))
    Fin.elim0 (Fin.tail J) = _
  rw [Tensor.covarAt_apply,(he _).fderiv_eq (𝕜 := ℝ),hD]
  letI : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fintype.sum_subsingleton _ (0 : Fin (0+1)),
    (he _).eq_of_nhds,Function.update_self,ContinuousLinearMap.flip_apply,expand,
    scalarHessian,oneFormD_apply]
  rfl

theorem lowered_derivative_chart (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U) (v w : X) :
    coefficients χ (fun q => (g q).comp (hg.vectorDerivative (gradient I g f) q))
      (χ p) v w = scalarHessian (coefficients χ g) (f ∘ χ.symm) (χ p) v w := by
  let e := differential hχ hp
  let D := hg.vectorDerivative (gradient I g f) p
  have he : coefficients χ g (χ p) (e (D (e.symm v))) w =
      g p (D (e.symm v)) (e.symm w) := by
    rw [coefficients_apply hχ hp]
    exact congrArg (fun z => g p z (e.symm w)) (e.symm_apply_apply _)
  rw [coefficients_apply hχ hp,ContinuousLinearMap.comp_apply,← he]
  unfold e D
  rw [gradient_deriv₂ hg hχ hp ho hf hu,ContinuousLinearEquiv.apply_symm_apply,
    ((hg.chart_metric hχ).invertible _ (χ.map_source hp)).self_apply_inverse]

theorem hessian_tensor (hg : SmoothMetric I g) (b : Basis ι ℝ X)
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U) :
    Tensor.hessian b hg f p = Tensor.ofFormField
      (fun q => (g q).comp (hg.vectorDerivative (gradient I g f) q)) p := by
  let χ := chartAt X p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source X p
  apply (Tensor.components (Tensor.preferred b p) 0 2).injective
  funext ij
  obtain ⟨i,J⟩ := ij
  rw [show i = Fin.elim0 from Subsingleton.elim _ _,hessian_preferred hg b ho hf hu J,
    Tensor.preferred,← Tensor.inChart_apply b hχ hp,Tensor.inChart_ofFormField b hχ _ _ _
      (χ.map_source hp),lowered_derivative_chart hg hχ hp ho hf hu]

theorem hessian_inChart (hg : SmoothMetric I g) (b : Basis ι ℝ X)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U) (J : Fin 2 → ι) :
    Tensor.inChart b χ (Tensor.hessian b hg f) Fin.elim0 J (χ p) =
      scalarHessian (coefficients χ g) (f ∘ χ.symm) (χ p) (b (J 0)) (b (J 1)) := by
  rw [Tensor.inChart_apply b hχ hp,hessian_tensor hg b ho hf hu,← Tensor.inChart_apply b hχ hp,
    Tensor.inChart_ofFormField b hχ _ _ _ (χ.map_source hp),
    lowered_derivative_chart hg hχ hp ho hf hu]

theorem trace_hessian (hg : IsRiemannian I g) (b : Basis ι ℝ X)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ho : IsOpen U) (hf : ContMDiffOn I R 2 f U) (hu : p ∈ U) :
    laplacian hg f p = ∑ i, ∑ j, (gram (coefficients χ g (χ p)) b)⁻¹ i j *
      Tensor.inChart b χ (Tensor.hessian b hg.toSmoothMetric f) Fin.elim0 ![i,j] (χ p) := by
  rw [laplace_chart₂ hg hχ hp ho hf hu,scalarLaplace,
    (hg.chart_metric hχ).metricTrace_eq_sum (χ.map_source hp) b]
  simp only [hessian_inChart hg.toSmoothMetric b hχ hp ho hf hu,Matrix.cons_val_zero,Matrix.cons_val_one]

end Curvature.Green
