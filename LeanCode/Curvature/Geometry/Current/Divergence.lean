import Curvature.Geometry.Levels
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Trace of a vector field reconstructed from a normal frame

At an included face the model differentiation is within the extended chart
target. The trace still sees every ambient direction.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Current

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {p : M} {f : M → ℝ} {Y : ∀ q : M, TangentSpace I q}

theorem scalar_entry_deriv (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p)
    (u : TangentSpace I p) :
    fderivWithin ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p).target (extChartAt I p p)
      (chartD I p p u) = mvfderiv I f p u := by
  let χ := extChartAt I p
  have ht := mem_extChartAt_target (I := I) p
  have hr := extChartAt_target_subset_range p ht
  have hdf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (χ.symm (χ p)) := by rwa [extChartAt_to_inv]
  have hi := mdifferentiableWithinAt_extChartAt_symm ht
  have hd := (hdf.comp_mdifferentiableWithinAt _ hi).differentiableWithinAt
  have he := mfderiv_comp_mfderivWithin _ hdf hi (I.uniqueMDiffOn _ hr)
  dsimp only [χ] at he
  rw [mfderivWithin_eq_fderivWithin, extChartAt_to_inv] at he
  rw [fderivWithin_subset (extChartAt_target_subset_range p)
    (uniqueDiffWithinAt_extChartAt_target p) hd, he]
  have hv := DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I)
      (mem_extChartAt_source p)) u
  rw [ContinuousLinearMap.comp_apply] at hv
  exact congrArg (mvfderiv I f p) hv

theorem scalar_entry_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p) :
    DifferentiableWithinAt ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p).target
      (extChartAt I p p) := by
  have hdf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I p).symm (extChartAt I p p)) :=
    by rwa [extChartAt_to_inv]
  exact ((hdf.comp_mdifferentiableWithinAt _
    (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target p))).differentiableWithinAt).mono
    (extChartAt_target_subset_range p)

set_option backward.isDefEq.respectTransparency false in
theorem vector_entry_diff (hY : MDifferentiableAt I I.tangent (T% Y) p) :
    DifferentiableWithinAt ℝ (vectorEntry I p Y) (extChartAt I p).target
      (extChartAt I p p) := by
  let e := trivializationAt E (TangentSpace I) p
  have hc := (mdifferentiableAt_section I Y).mp hY
  have heq : EqOn (vectorEntry I p Y)
      ((fun q => (e (TotalSpace.mk' E q (Y q))).2) ∘ (extChartAt I p).symm)
      (extChartAt I p).target := by
    intro z hz
    let q := (extChartAt I p).symm z
    have hq : q ∈ (chartAt H p).source := by
      rw [← extChartAt_source I]
      exact (extChartAt I p).map_target hz
    have he : q ∈ e.baseSet := by simpa [e] using hq
    change chartD I p q (Y q) = (e (TotalSpace.mk' E q (Y q))).2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ he]
    unfold e
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hq]
    rfl
  exact (scalar_entry_diff hc).congr heq (heq (mem_extChartAt_target p))

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    {ι : Type*} [Fintype ι] {X : ι → ∀ q : M, TangentSpace I q}

/-- In a frame that is normal at `p`, only derivatives of the scalar components
contribute to the derivative at `p`. -/
theorem derivative_of_components (hg : SmoothMetric I g)
    (hX : ∀ i, MDifferentiableAt I I.tangent (T% (X i)) p)
    (hn : ∀ i, hg.vectorDerivative (X i) p = 0)
    {a : ι → M → ℝ} (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (a i) p)
    (u : TangentSpace I p) :
    hg.vectorDerivative (fun q => ∑ i, a i q • X i q) p u =
      ∑ i, mvfderiv I (a i) p u • X i p := by
  let χ := extChartAt I p
  let L := chartD I p p
  let Γ := christoffel (hg.representative p) (χ p) (L u)
  have he : vectorEntry I p (fun q => ∑ i, a i q • X i q) =
      fun z => ∑ i, (a i ∘ χ.symm) z • vectorEntry I p (X i) z := by
    funext z
    unfold vectorEntry
    simp only [map_sum, map_smul, χ, Function.comp_apply]
  have hd : L.IsInvertible := chartD_invertible I (mem_extChartAt_source p)
  have hu (Z : ∀ q : M, TangentSpace I q) : L (hg.vectorDerivative Z p u) =
      fderivWithin ℝ (vectorEntry I p Z) χ.target (χ p) (L u) + Γ (L (Z p)) := by
    unfold SmoothMetric.vectorDerivative vectorDerivativeInChart
    exact hd.self_apply_inverse _
  have hz (i : ι) : fderivWithin ℝ (vectorEntry I p (X i)) χ.target (χ p) (L u) +
      Γ (L (X i p)) = 0 := by rw [← hu, hn, zero_apply, map_zero]
  have hh := uniqueDiffWithinAt_extChartAt_target (I := I) p
  apply hd.injective
  rw [hu, he, fderivWithin_fun_sum (A := fun i z => (a i ∘ χ.symm) z • vectorEntry I p (X i) z) hh
    (fun i _ => (scalar_entry_diff (ha i)).smul (vector_entry_diff (hX i))),
    sum_apply, map_sum L, map_sum Γ, ← Finset.sum_add_distrib, map_sum L]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderivWithin_fun_smul hh (scalar_entry_diff (ha i)) (vector_entry_diff (hX i)),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, scalar_entry_deriv (ha i),
    Function.comp_apply, extChartAt_to_inv, vectorEntry_apply (mem_extChartAt_source p),
    map_smul, map_smul, map_smul]
  have H := congrArg (fun z => a i p • z) (hz i)
  rw [smul_add, smul_zero] at H
  rw [add_right_comm, H, zero_add]

/-- Divergence as the trace of the geometric derivative, computed on a normal frame. -/
theorem trace_of_components (hg : SmoothMetric I g)
    (hX : ∀ i, MDifferentiableAt I I.tangent (T% (X i)) p)
    (hn : ∀ i, hg.vectorDerivative (X i) p = 0)
    (b : Basis ι ℝ (TangentSpace I p)) (hb : ∀ i, X i p = b i)
    {a : ι → M → ℝ} (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (a i) p) :
    LinearMap.trace ℝ _ (hg.vectorDerivative (fun q => ∑ i, a i q • X i q) p).toLinearMap =
      ∑ i, mvfderiv I (a i) p (X i p) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    derivative_of_components hg hX hn ha]
  simp [hb, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

end Curvature.Current
