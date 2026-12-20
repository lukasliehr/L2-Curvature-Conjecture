import Curvature.Geometry.Atlas
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The chart bracket on vector fields and functions

Part 2, `st:xb-010:chart-bracket`. All assertions are local in an arbitrary
compatible chart. Sections can be extended by zero off their given open domain.
-/

open Filter Module Set IsManifold VectorField Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {χ : OpenPartialHomeomorph M E} {p : M}

local notation "I" => 𝓘(ℝ, E)

/-- The coordinate vector field on the target of an arbitrary compatible chart. -/
def vectorCoords (χ : OpenPartialHomeomorph M E) (V : ∀ p : M, TangentSpace I p) : E → E :=
  mpullback I I χ.symm V

set_option backward.isDefEq.respectTransparency false in
theorem vectorCoords_apply (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (V : ∀ p : M, TangentSpace I p) :
    vectorCoords χ V (χ p) = differential hχ hp (V p) := by
  have he : (mfderiv I I χ.symm (χ p)).inverse = (differential hχ hp).toContinuousLinearMap := by
    apply ContinuousLinearMap.inverse_eq
    · ext v
      exact (differential hχ hp).symm_apply_apply v
    · ext v
      exact (differential hχ hp).apply_symm_apply v
  unfold vectorCoords
  rw [mpullback_apply, χ.left_inv hp, he]
  rfl

/-- Scalar differentiation in a direction commutes with the coordinate change. -/
theorem vectorCoords_action (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    {u : M → ℝ} (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u p) (V : ∀ p : M, TangentSpace I p) :
    fderiv ℝ (u ∘ χ.symm) (χ p) (vectorCoords χ V (χ p)) = mvfderiv I u p (V p) := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq hu hi (χ.left_inv hp)
  rw [mfderiv_eq_fderiv, χ.left_inv hp] at he
  rw [he, vectorCoords_apply hχ hp]
  change mvfderiv I u p ((differential hχ hp).symm (differential hχ hp (V p))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] {V W : ∀ p : M, TangentSpace 𝓘(ℝ, E) p}

set_option backward.isDefEq.respectTransparency false in
theorem differentiableAt_vectorCoords (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hV : MDifferentiableAt I (I).tangent (T% V) p) :
    DifferentiableAt ℝ (vectorCoords χ V) (χ p) := by
  letI := FiniteDimensional.complete ℝ E
  have hi := contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)
  have hv : MDifferentiableAt I (I).tangent (T% V) (χ.symm (χ p)) := by rwa [χ.left_inv hp]
  have hinv : (mfderiv I I χ.symm (χ p)).IsInvertible := ⟨(differential hχ hp).symm, rfl⟩
  have hc := hv.mpullback_vectorField hi hinv
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  apply MDifferentiableAt.differentiableAt
  exact (contMDiff_snd_tangentBundle_modelSpace E I).contMDiffAt.mdifferentiableAt one_ne_zero
    |>.comp _ hc

set_option backward.isDefEq.respectTransparency false in
/-- In arbitrary coordinates the geometric bracket equals the ordinary Lie bracket. -/
theorem chart_bracket (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hV : MDifferentiableAt I (I).tangent (T% V) p)
    (hW : MDifferentiableAt I (I).tangent (T% W) p) :
    differential hχ hp (mlieBracket I V W p) =
      fderiv ℝ (vectorCoords χ W) (χ p) (vectorCoords χ V (χ p)) -
      fderiv ℝ (vectorCoords χ V) (χ p) (vectorCoords χ W (χ p)) := by
  letI := FiniteDimensional.complete ℝ E
  letI : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2 : minSmoothness ℝ 2 ≤ ∞)
  have hi := contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)
  have hv : MDifferentiableAt I (I).tangent (T% V) (χ.symm (χ p)) := by rwa [χ.left_inv hp]
  have hw : MDifferentiableAt I (I).tangent (T% W) (χ.symm (χ p)) := by rwa [χ.left_inv hp]
  have he := mpullback_mlieBracket hv hw hi
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  conv_rhs at he =>
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  rw [← vectorCoords_apply hχ hp]
  exact he

/-- Coordinate-index formula, expressed in any finite model basis, including
the empty basis in dimension zero. -/
theorem chart_bracket_sum (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hV : MDifferentiableAt I (I).tangent (T% V) p)
    (hW : MDifferentiableAt I (I).tangent (T% W) p)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (k : ι) :
    b.coord k (differential hχ hp (mlieBracket I V W p)) =
      ∑ i, (b.repr (vectorCoords χ V (χ p)) i *
          b.coord k (fderiv ℝ (vectorCoords χ W) (χ p) (b i)) -
        b.repr (vectorCoords χ W (χ p)) i *
          b.coord k (fderiv ℝ (vectorCoords χ V) (χ p) (b i))) := by
  rw [chart_bracket hχ hp hV hW]
  conv_lhs =>
    rw [← b.sum_repr (vectorCoords χ V (χ p)), ← b.sum_repr (vectorCoords χ W (χ p))]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_sub_distrib]

variable {u : M → ℝ} {U : Set M}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem smooth_scalar_coords (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) 2 u p) :
    ContDiffAt ℝ 2 (u ∘ χ.symm) (χ p) := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have h : ContMDiffAt I 𝓘(ℝ, ℝ) 2 u (χ.symm (χ p)) := by rwa [χ.left_inv hp]
  exact contMDiffAt_iff_contDiffAt.mp (h.comp (χ p) hi)

/-- Compute a second scalar derivative in the same chart. -/
theorem iterated_action (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hU : IsOpen U) (hpU : p ∈ U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 2 u U)
    (hW : MDifferentiableAt I (I).tangent (T% W) p) (V : ∀ p : M, TangentSpace I p) :
    mvfderiv I (fun q => mvfderiv I u q (W q)) p (V p) =
      fderiv ℝ (fun y => fderiv ℝ (u ∘ χ.symm) y (vectorCoords χ W y))
        (χ p) (vectorCoords χ V (χ p)) := by
  let L := fun y => fderiv ℝ (u ∘ χ.symm) y (vectorCoords χ W y)
  have H := smooth_scalar_coords hχ hp (hu.contMDiffAt (hU.mem_nhds hpU))
  have hd : DifferentiableAt ℝ L (χ p) :=
    ((H.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_vectorCoords hχ hp hW)
  have he : (fun q => mvfderiv I u q (W q)) =ᶠ[𝓝 p] L ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hp, hU.mem_nhds hpU] with q hq hqU
    exact (vectorCoords_action hχ hq
      ((hu.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt two_ne_zero) W).symm
  have hdχ := (contMDiffAt_of_mem_maximalAtlas hχ hp).mdifferentiableAt (by simp)
  have hd' := he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))
  rw [mfderiv_comp _ hd.mdifferentiableAt hdχ, mfderiv_eq_fderiv] at hd'
  rw [vectorCoords_apply hχ hp]
  exact DFunLike.congr_fun hd' (V p)

/-- `st:xb-010:chart-bracket` on a scalar test. Choose the preferred chart for the
proof. The resulting identity no longer mentions a chart. -/
theorem bracket_action (hU : IsOpen U) (hp : p ∈ U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 2 u U)
    (hV : MDifferentiableAt I (I).tangent (T% V) p)
    (hW : MDifferentiableAt I (I).tangent (T% W) p) :
    mvfderiv I u p (mlieBracket I V W p) =
      mvfderiv I (fun q => mvfderiv I u q (W q)) p (V p) -
      mvfderiv I (fun q => mvfderiv I u q (V q)) p (W p) := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have h := mem_chart_source E p
  have hu' := hu.contMDiffAt (hU.mem_nhds hp)
  rw [← vectorCoords_action hχ h (hu'.mdifferentiableAt two_ne_zero),
    vectorCoords_apply hχ h, chart_bracket hχ h hV hW, iterated_action hχ h hU hp hu hW,
    iterated_action hχ h hU hp hu hV]
  exact fderiv_apply_lieBracket (smooth_scalar_coords hχ h hu') (by simp)
    (differentiableAt_vectorCoords hχ h hW) (differentiableAt_vectorCoords hχ h hV)

end Curvature.Atlas
