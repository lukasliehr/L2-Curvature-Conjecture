import Curvature.Geometry.Bochner.Scalar
import Curvature.Tensor.Derivative

/-!
# The scalar jets in the tensor convention

For `st:geometry:bochner-lemma`, identify the first, second and third
covariant derivatives of the scalar tensor in any maximal-atlas chart.
The new direction precedes all existing slots.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bochner
open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {x : E} {f : M → ℝ}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ, E)

abbrev dfTensor (b : Basis ι ℝ E) (hg : SmoothMetric I g) (f : M → ℝ) :=
  Tensor.covariantDerivative b hg (Tensor.scalar E f)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smooth_coords (hχ : χ ∈ maximalAtlas I ∞ M) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (f ∘ χ.symm) χ.target :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχ))

theorem df_inChart (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (b : Basis ι ℝ E) (J : Fin 1 → ι) (hx : x ∈ χ.target) :
    Tensor.inChart b χ (dfTensor b hg f) Fin.elim0 J x =
      fderiv ℝ (f ∘ χ.symm) x (b (J 0)) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  have hr := Tensor.smooth_scalar b isOpen_univ hf.contMDiffOn
  have he : Tensor.inChart b χ (Tensor.scalar E f) Fin.elim0 (Fin.tail J) =ᶠ[𝓝 (χ p)]
      f ∘ χ.symm := by
    filter_upwards [χ.open_target.mem_nhds hx] with y hy using Tensor.inChart_scalar b hχ f _ _ hy
  rw [dfTensor, Tensor.covariantDerivative_inChart hg hχ hp isOpen_univ (mem_univ p) hr,
    Tensor.covarAt_apply, he.fderiv_eq (𝕜 := ℝ)]
  simp

omit [FiniteDimensional ℝ E] in
private theorem expand (b : Basis ι ℝ E) (α : Lin E ℝ) (u : E) :
    ∑ i, b.dualBasis i u * α (b i) = α u := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.dualBasis_apply]

theorem hessian_inChart (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (b : Basis ι ℝ E) (J : Fin 2 → ι) (hx : x ∈ χ.target) :
    Tensor.inChart b χ (Tensor.hessian b hg f) Fin.elim0 J x =
      scalarHessian (coefficients χ g) (f ∘ χ.symm) x (b (J 0)) (b (J 1)) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  have hr := Tensor.smooth_covariantDerivative hg isOpen_univ
    (Tensor.smooth_scalar b isOpen_univ hf.contMDiffOn)
  have he (Q : Fin 1 → ι) : Tensor.inChart b χ (dfTensor b hg f) Fin.elim0 Q =ᶠ[𝓝 (χ p)]
      fun y => fderiv ℝ (f ∘ χ.symm) y (b (Q 0)) := by
    filter_upwards [χ.open_target.mem_nhds hx] with y hy using df_inChart hg hχ hf b Q hy
  have hd := ((((smooth_coords hχ hf).fderiv_of_isOpen χ.open_target (m := ∞) (by simp)).contDiffAt
    (χ.open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hD := (hasFDerivAt_eval hd (b (Fin.tail J 0))).fderiv
  unfold dfTensor at he
  rw [Tensor.hessian, Tensor.covariantDerivative_inChart hg hχ hp isOpen_univ (mem_univ p) hr,
    Tensor.covarAt_apply, (he _).fderiv_eq (𝕜 := ℝ), hD]
  letI : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fintype.sum_subsingleton _ (0 : Fin (0+1)),
    (he _).eq_of_nhds, Function.update_self, ContinuousLinearMap.flip_apply, expand,
    scalarHessian, oneFormD_apply]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem expand_left (b : Basis ι ℝ E) (B : Chart.Form E) (u v : E) :
    ∑ i, b.dualBasis i u * B (b i) v = B u v := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Basis.dualBasis_apply]

theorem third_inChart (hg : SmoothMetric I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (b : Basis ι ℝ E) (J : Fin 3 → ι) (hx : x ∈ χ.target) :
    Tensor.inChart b χ (Tensor.covariantDerivative b hg (Tensor.hessian b hg f)) Fin.elim0 J x =
      formD (coefficients χ g) (scalarHessian (coefficients χ g) (f ∘ χ.symm)) x
        (b (J 0)) (b (J 1)) (b (J 2)) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  have hr : Tensor.RegularOn b ∞ (Tensor.hessian b hg f) univ :=
    Tensor.smooth_covariantDerivative hg isOpen_univ (Tensor.smooth_covariantDerivative hg isOpen_univ
      (Tensor.smooth_scalar b isOpen_univ hf.contMDiffOn))
  have he (Q : Fin 2 → ι) : Tensor.inChart b χ (Tensor.hessian b hg f) Fin.elim0 Q =ᶠ[𝓝 (χ p)]
      fun y => scalarHessian (coefficients χ g) (f ∘ χ.symm) y (b (Q 0)) (b (Q 1)) := by
    filter_upwards [χ.open_target.mem_nhds hx] with y hy using hessian_inChart hg hχ hf b Q hy
  have hd := (((hg.chart_metric hχ).smooth_scalarHessian (smooth_coords hχ hf)).contDiffAt
    (χ.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hD := (hasFDerivAt_eval (hasFDerivAt_eval hd.hasFDerivAt (b (Fin.tail J 0)))
    (b (Fin.tail J 1))).fderiv
  rw [Tensor.covariantDerivative_inChart hg hχ hp isOpen_univ (mem_univ p) hr,
    Tensor.covarAt_apply, (he _).fderiv_eq (𝕜 := ℝ), hD, formD_apply hd]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_two,
    (he _).eq_of_nhds, Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), ContinuousLinearMap.flip_apply,
    expand_left, expand]
  rfl

end Curvature.Bochner
