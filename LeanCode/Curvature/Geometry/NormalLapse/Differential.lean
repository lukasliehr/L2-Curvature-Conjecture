import Curvature.Geometry.NormalLapse.Basic
import Curvature.Geometry.Time.Regularity

/-!
# Derivatives of the product map

For `st:a30-smooth-trace:normal-lapse`, identify both columns of the
differential with the actual time velocity and the slice differential.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open NormalFoliation (space time)
open Atlas (differential)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]

local notation "S" => 𝓘(ℝ,V)

variable [FiniteDimensional ℝ E]

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N V} {a : M}
    {s : ℝ} {x : N}

variable [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N]
    (P : Product (V := V) I g J t X)

namespace Rep

variable (R : Rep I J X χ a)

include P in
omit [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem time_deriv (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hr : (s,χ x) ∈ R.D) :
    fderiv ℝ R.f (s,χ x) (time V) =
      chartD I a (X (s,x)) (normalVelocity I g t (X (s,x))) := by
  have hd : HasDerivAt (fun r => R.f (r,χ x)) (fderiv ℝ R.f (s,χ x) (time V)) s :=
    ((R.smooth.contDiffAt (R.isOpen.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (χ x)))
  have he : (fun r => R.f (r,χ x)) =ᶠ[𝓝[J.carrier] s]
      fun r => extChartAt I a (X (r,x)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((continuous_id.prodMk continuous_const).continuousAt
        |>.preimage_mem_nhds (R.isOpen.mem_nhds hr))] with r hu hm
    exact R.agrees r hu _ hx hm
  have H := (P.velocity s hs x a (R.maps s hs x hx hr)).congr_of_eventuallyEq_of_mem he hs
  exact (hd.hasDerivWithinAt.derivWithin (J.uniqueDiff s hs)).symm.trans
    (H.derivWithin (J.uniqueDiff s hs))

include P in
theorem space_deriv (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hr : (s,χ x) ∈ R.D) (u : V) :
    fderiv ℝ R.f (s,χ x) (space u) =
      chartD I a (X (s,x)) (mfderiv S I (leaf X s) x ((differential hχ hx).symm u)) := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt
    (by simp)
  have hj := (P.leaf_smooth hs).mdifferentiable (by simp) (χ.symm (χ x))
  have ho : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) ((leaf X s ∘ χ.symm) (χ x)) := by
    rw [Function.comp_apply,χ.left_inv hx]
    exact mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact R.maps s hs x hx hr)
  have H := mfderiv_comp (χ x) ho (hj.comp (χ x) hi)
  rw [mfderiv_eq_fderiv, mfderiv_comp (χ x) hj hi] at H
  simp only [Function.comp_apply] at H
  rw [χ.left_inv hx] at H
  have he : (extChartAt I a ∘ leaf X s ∘ χ.symm) =ᶠ[𝓝 (χ x)] NormalFoliation.slice R.f s := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hx),
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (R.isOpen.mem_nhds hr)] with y hy hu
    have hh := R.agrees s hs (χ.symm y) (χ.map_target hy) (by rwa [χ.right_inv hy])
    rw [χ.right_inv hy] at hh
    exact hh.symm
  have hd := (R.smooth.contDiffAt (R.isOpen.mem_nhds hr)).differentiableAt (by simp)
  rw [he.fderiv_eq,NormalFoliation.slice_derivative hd] at H
  exact DFunLike.congr_fun H u

end Rep

include P in
theorem Product.leaf_injective (hs : s ∈ J.carrier) (x : N) :
    Function.Injective (mfderiv S I (leaf X s) x) := by
  let χ := chartAt V x
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨R,hr⟩ := P.chart χ hc s hs x hx _ (mem_extChartAt_source _)
  have hu := (R.invertible (s,χ x) ⟨⟨hs,χ.map_source hx⟩,hr⟩).injective
  intro u v he
  apply (differential hc hx).injective
  have hd : space (differential hc hx u) = space (differential hc hx v) := by
    apply hu
    rw [R.space_deriv P hc hs hx hr,R.space_deriv P hc hs hx hr,
      ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,he]
  exact congrArg Prod.snd hd

end Curvature.NormalLapse
