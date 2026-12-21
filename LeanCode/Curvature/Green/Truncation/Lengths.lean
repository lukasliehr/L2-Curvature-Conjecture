import Curvature.Green.Truncation.Bundle

/-!
# Integrable lengths of compactly supported sections

The differential length can be computed in a smooth local orthonormal
frame around every point. It is continuous and vanishes off the support
of the original section. Compact support here is the compactness of the
closure of the set where the section norm is nonzero.

See `st:green:truncation-bounds`.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Green
open Hilbert Hilbert.ManifoldEnergy
open Harmonic (X volumeMeasure)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x}
local notation "T" => (fun x : M => TangentSpace I x)

variable [ContMDiffVectorBundle ∞ B V I] [IsContMDiffRiemannianBundle I ∞ B V]
    (hZ : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ,B)) ∞ (T% Z))

include hZ in
omit [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ B V I] in
theorem section_length_continuous : Continuous (fun x => ‖Z x‖) := by
  simpa only [sectionSquare,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using!
    (sectionSquare_smooth hZ).continuous.sqrt

variable [SecondCountableTopology M]

include hZ in
omit [ContMDiffVectorBundle ∞ B V I] in
theorem derivativeLength_continuous (hg : IsRiemannian I g) (hd : Current.SmoothConnection D) :
    Continuous (derivativeLength hg D Z) := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI : IsContMDiffRiemannianBundle I ∞ X T :=
    ⟨hg.bundleMetric.inner,hg.bundleMetric.contMDiff,fun _ _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt X T p
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let w := orthonormalizedFrame (e.localFrame b)
  obtain ⟨hw,hw'⟩ := orthonormalize_frame (e.isLocalFrameOn_localFrame_baseSet I ∞ b)
  have hc (i : Fin 3) : ContinuousOn (fun x => ‖D Z x (w i x)‖ ^ 2) e.baseSet := by
    have H := Current.smooth_along D (hd _ e.open_baseSet) hZ.contMDiffOn (hw.contMDiffOn i)
    let Y : ∀ x, V x := Current.along D (w i) Z
    simpa only [real_inner_self_eq_norm_sq] using!
      (ContMDiffOn.inner_bundle (E := V) (b := id) (v := Y)
        (w := Y) H H).continuousOn
  have hc' : ContinuousOn (derivativeLength hg D Z) e.baseSet := by
    refine (continuousOn_finsetSum Finset.univ (fun i _ => hc i)).sqrt.congr ?_
    intro x hx
    let B := OrthonormalBasis.mk (hw' x hx) (hw.generating hx)
    rw [derivativeLength_eq hg D Z x B]
    simp only [Current.mapLength,Current.length,B,OrthonormalBasis.coe_mk]
    rfl
  exact hc'.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt X T p))

include hZ in
omit [IsContMDiffRiemannianBundle I ∞ B V] [ContMDiffVectorBundle ∞ B V I] in
theorem derivativeLength_zero (hg : IsRiemannian I g) (D : CovariantDerivative I B V)
    {x : M} (hx : x ∉ tsupport (fun y => ‖Z y‖)) :
    derivativeLength hg D Z x = 0 := by
  have he : ∀ᶠ y in 𝓝 x, Z y = 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    exact norm_eq_zero.mp hy
  have h₀ : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ,B)) ∞ (T% (0 : ∀ x, V x)) :=
    contMDiff_zeroSection ℝ V
  have hD : D Z x = 0 := by
    rw [D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hZ.mdifferentiable (by simp) x) (h₀.mdifferentiable (by simp) x) univ_mem he,D.zero]
    rfl
  letI : RiemannianBundle T := hg.tangentMetric
  simp [derivativeLength,hD,Current.mapLength,Current.length]

include hZ in
omit [ContMDiffVectorBundle ∞ B V I] in
theorem derivativeLength_mem [MeasurableSpace M] [BorelSpace M] [T2Space M]
    (hg : IsRiemannian I g) (hd : Current.SmoothConnection D)
    (hk : HasCompactSupport (fun y => ‖Z y‖)) :
    MemLp (derivativeLength hg D Z) 2 (volumeMeasure hg) := by
  letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
    (hg.toSmoothMetric.volumeMeasure_properties _).1
  apply (derivativeLength_continuous hZ hg hd).memLp_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (tsupport (fun y => ‖Z y‖)) from hk) ?_
  exact fun _ hx => by_contra fun hy => hx (derivativeLength_zero hZ hg D hy)

end Curvature.Green
