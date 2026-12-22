import Curvature.Optical.AngularGeometry.ProjectedRule
import Curvature.Optical.InducedConnection.Inclusion

/-!
# The restricted ambient connection along a map

`st:fm114-1:metric-projection`, submanifolds. For a smooth map `j : P → N` into a manifold with a
smooth nondegenerate metric, the Levi-Civita connection of `N` acts on sections of `TN|_P` by the
coordinate formula. On restrictions of ambient fields it is the ambient derivative, so it does not
depend on extensions. The target may have a boundary face, where the derivative is one-sided.
-/

open Module Finset Function Filter Bundle Set
open scoped Matrix Topology Manifold ContDiff
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart

section Chain

variable {A H M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H]
    {I : ModelWithCorners ℝ A H} [TopologicalSpace M] [ChartedSpace H M] {p : M}
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The chain rule for a function of two vector-valued functions on a manifold. -/
theorem mvfderiv_comp₂ {f : M → X} {g : M → Y} {φ : X × Y → Z} {φ' : X × Y →L[ℝ] Z}
    (hf : MDifferentiableAt I 𝓘(ℝ,X) f p) (hg : MDifferentiableAt I 𝓘(ℝ,Y) g p)
    (hφ : HasFDerivAt φ φ' (f p,g p)) :
    MDifferentiableAt I 𝓘(ℝ,Z) (fun q => φ (f q,g q)) p ∧ ∀ u : TangentSpace I p,
      mvfderiv I (fun q => φ (f q,g q)) p u = φ' (mvfderiv I f p u,mvfderiv I g p u) := by
  have hs : (fun q => ContinuousLinearMap.inl ℝ X Y (f q)) +
      (fun q => ContinuousLinearMap.inr ℝ X Y (g q)) = fun q => (f q,g q) := by
    funext q
    simp
  have hd : HasMFDerivAt I 𝓘(ℝ,X × Y) ((fun q => ContinuousLinearMap.inl ℝ X Y (f q)) +
      fun q => ContinuousLinearMap.inr ℝ X Y (g q)) p
      ((ContinuousLinearMap.inl ℝ X Y).comp (mvfderiv I f p) +
        (ContinuousLinearMap.inr ℝ X Y).comp (mvfderiv I g p)) :=
    ((ContinuousLinearMap.inl ℝ X Y).hasFDerivAt.hasMFDerivAt.comp p hf.hasMFDerivAt).add
      ((ContinuousLinearMap.inr ℝ X Y).hasFDerivAt.hasMFDerivAt.comp p hg.hasMFDerivAt)
  rw [hs] at hd
  have hc := (show HasFDerivAt φ φ' ((fun q => (f q,g q)) p) from hφ).hasMFDerivAt.comp p hd
  refine ⟨hc.mdifferentiableAt,fun u => (DFunLike.congr_fun hc.mfderiv u).trans ?_⟩
  change φ' ((ContinuousLinearMap.inl ℝ X Y) (mvfderiv I f p u) +
    (ContinuousLinearMap.inr ℝ X Y) (mvfderiv I g p u)) = _
  simp

/-- The evaluation of a family of linear maps on a vector-valued function. -/
theorem mvfderiv_apply₂ {f : M → X →L[ℝ] Z} {g : M → X}
    (hf : MDifferentiableAt I 𝓘(ℝ,X →L[ℝ] Z) f p) (hg : MDifferentiableAt I 𝓘(ℝ,X) g p) :
    MDifferentiableAt I 𝓘(ℝ,Z) (fun q => f q (g q)) p ∧ ∀ u : TangentSpace I p,
      mvfderiv I (fun q => f q (g q)) p u = f p (mvfderiv I g p u) + mvfderiv I f p u (g p) :=
  mvfderiv_comp₂ hf hg ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := Z)).hasFDerivAt
    (f p,g p))

/-- The chart form of the derivative of a vector-valued function. -/
theorem vector_entry_deriv [IsManifold I ∞ M] {f : M → X} (hf : MDifferentiableAt I 𝓘(ℝ,X) f p)
    (u : TangentSpace I p) :
    fderivWithin ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p).target (extChartAt I p p)
      (chartD I p p u) = mvfderiv I f p u := by
  have ht := mem_extChartAt_target (I := I) p
  have hdf : MDifferentiableAt I 𝓘(ℝ,X) f ((extChartAt I p).symm (extChartAt I p p)) := by
    rwa [extChartAt_to_inv]
  have hi := mdifferentiableWithinAt_extChartAt_symm (I := I) ht
  have hd := (hdf.comp_mdifferentiableWithinAt _ hi).differentiableWithinAt
  have he := mfderiv_comp_mfderivWithin _ hdf hi
    (I.uniqueMDiffOn _ (extChartAt_target_subset_range p ht))
  rw [mfderivWithin_eq_fderivWithin,extChartAt_to_inv] at he
  rw [fderivWithin_subset (extChartAt_target_subset_range p)
    (uniqueDiffWithinAt_extChartAt_target p) hd,he]
  have hv := DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (mem_extChartAt_source p)) u
  rw [ContinuousLinearMap.comp_apply] at hv
  exact congrArg (mvfderiv I f p) hv

end Chain

namespace Along

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {P N : Type*} [TopologicalSpace P] [TopologicalSpace N] [ChartedSpace H P] [ChartedSpace K N]
    [IsManifold J ∞ N] {h : BilinearField J N} {j : P → N} {p : P}

variable (J j p) in
/-- The components of a section of `TN|_P` in the preferred chart at `j p`. -/
def entry (Z : ∀ q, TangentSpace J (j q)) (q : P) : F := chartD J (j p) (j q) (Z q)

variable (I J j p) in
/-- A section of `TN|_P` is differentiable at p. -/
def Smooth (Z : ∀ q, TangentSpace J (j q)) : Prop :=
  MDifferentiableAt I J.tangent (fun q => (⟨j q,Z q⟩ : TangentBundle J N)) p

theorem smooth_iff (hj : MDifferentiableAt I J j p) (Z : ∀ q, TangentSpace J (j q)) :
    Smooth I J j p Z ↔ MDifferentiableAt I 𝓘(ℝ,F) (entry J j p Z) p := by
  have he : ∀ᶠ q in 𝓝 p, entry J j p Z q =
      (trivializationAt F (TangentSpace J) (j p) ⟨j q,Z q⟩).2 := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds
      ((chartAt K (j p)).open_source.mem_nhds (mem_chart_source K (j p)))] with q hq
    have hb : j q ∈ (trivializationAt F (TangentSpace J) (j p)).baseSet := by simpa using hq
    change chartD J (j p) (j q) (Z q) = _
    rw [← (trivializationAt F (TangentSpace J) (j p)).continuousLinearMapAt_apply_of_mem ℝ hb,
      TangentBundle.continuousLinearMapAt_trivializationAt hq]
    rfl
  rw [Smooth,mdifferentiableAt_totalSpace]
  exact ⟨fun h => h.2.congr_of_eventuallyEq he,fun h => ⟨hj,h.congr_of_eventuallyEq
    (he.mono fun _ hq => hq.symm)⟩⟩

variable [FiniteDimensional ℝ F]

variable (I) in
/-- The restricted Levi-Civita connection on sections of `TN|_P`. In the preferred chart it is
`∂_u Z + Γ(dj u,Z)`. -/
def derivative (hh : SmoothMetric J h) (Z : ∀ q, TangentSpace J (j q)) (p : P)
    (u : TangentSpace I p) : TangentSpace J (j p) :=
  (chartD J (j p) (j p)).inverse (mvfderiv I (entry J j p Z) p u +
    christoffel (hh.representative (j p)) (extChartAt J (j p) (j p))
      (chartD J (j p) (j p) (mfderiv I J j p u)) (chartD J (j p) (j p) (Z p)))

theorem derivative_chart (hh : SmoothMetric J h) (Z : ∀ q, TangentSpace J (j q))
    (u : TangentSpace I p) : chartD J (j p) (j p) (derivative I hh Z p u) =
      mvfderiv I (entry J j p Z) p u +
        christoffel (hh.representative (j p)) (extChartAt J (j p) (j p))
          (chartD J (j p) (j p) (mfderiv I J j p u)) (chartD J (j p) (j p) (Z p)) :=
  (chartD_invertible J (mem_extChartAt_source (j p))).self_apply_inverse _

/-- On the restriction of an ambient field the restricted connection is the ambient derivative.
In particular the ambient derivative along `P` does not depend on the extension. -/
theorem derivative_ambient (hh : SmoothMetric J h) (hj : MDifferentiableAt I J j p)
    {Z : ∀ q : N, TangentSpace J q} (hZ : MDifferentiableAt J J.tangent (T% Z) (j p))
    (u : TangentSpace I p) : Smooth I J j p (fun q => Z (j q)) ∧
      derivative I hh (fun q => Z (j q)) p u = hh.vectorDerivative Z (j p) (mfderiv I J j p u) := by
  have hz : MDifferentiableAt J 𝓘(ℝ,F) (entry J (id : N → N) (j p) Z) (j p) :=
    (smooth_iff (I := J) (j := (id : N → N)) mdifferentiableAt_id Z).mp hZ
  have hs : MDifferentiableAt I 𝓘(ℝ,F) (entry J j p fun q => Z (j q)) p :=
    MDifferentiableAt.comp p hz hj
  refine ⟨(smooth_iff hj _).mpr hs,?_⟩
  apply (chartD_invertible J (mem_extChartAt_source (I := J) (j p))).injective
  rw [derivative_chart,Current.tangent_derivative_apply]
  refine congrArg (· + _) ?_
  have hc := DFunLike.congr_fun (mfderiv_comp p hz hj) u
  exact hc.trans (vector_entry_deriv hz _).symm

end Along

end Curvature.Optical.AngularGeometry
