import Curvature.Optical.Hodge.Setting.Forms
import Curvature.Optical.Hodge.Sections
import Curvature.Geometry.Optical.Smooth
import Curvature.Measure.Divergence
import Curvature.Sharp.Frame.Slots

/-!
# Components on a smooth transported plane

Definition 76.1 (`st:hodge:setting`), parts (5)–(7). Work in the
given parallel orthonormal frame. No comparison at spatial infinity
is assumed. The divergence of a frame vector is the trace of the
connection coefficients in that same frame.
-/

open Filter MeasureTheory Module Set IsManifold Bundle
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge
open Sharp (X time slab)
open Sharp.Frame (Word ListSpace Basis₂ SlabField)

abbrev Components (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) := EuclideanSpace 𝕜 (Word r)
abbrev Gradient (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) := PiLp 2 (fun _ : Fin 2 => Components 𝕜 r)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Setting s E M) {r q : ℕ}

namespace Setting

local notation "I" => 𝓘(ℝ,X)
local notation "D" => ClosedData.cylinder 0 s X

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem list_pair (F G : SlabField r q) {z : ℝ × X} (hz : z ∈ D) :
    H.pair F G z = ⟪H.list F z,H.list G z⟫_ℝ := by
  have he (i j) : H.flat z (H.e z.1 z.2 i) (H.e z.1 z.2 j) =
      if i = j then 1 else 0 := (H.flat_apply hz _ _).trans (H.parallel.ortho _ hz.1 _ _ _)
  rw [Geometry.pair, Tensor.metricPair_ortho he, PiLp.inner_apply, ← (Sharp.Frame.words r q).sum_comp]
  exact Finset.sum_congr rfl fun ij _ => by
    obtain ⟨i,j⟩ := ij
    change _ = ⟪Sharp.Frame.components _ _ _ _ (Fin.append i j),
      Sharp.Frame.components _ _ _ _ (Fin.append i j)⟫_ℝ
    rw [Sharp.Frame.components_append, Sharp.Frame.components_append, Real.inner_apply, mul_comm]

theorem list_length (F : SlabField r q) {z : ℝ × X} (hz : z ∈ D) :
    H.length F z = ‖H.list F z‖ := by
  change Real.sqrt (H.pair F F z) = _
  rw [H.list_pair F F hz, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem area_finite (ht : t ∈ Icc 0 s) : IsLocallyFiniteMeasure (H.area t) := by
  rw [← H.area_metric ht]
  exact ((H.γ_metric ht).toSmoothMetric.volumeMeasure_properties
    (EuclideanSpace.basisFun (Fin 2) ℝ)).1

theorem area_ae (ht : t ∈ Icc 0 s) {P : X → Prop} :
    (∀ᵐ y ∂H.area t, P y) ↔ ∀ᵐ y ∂volume, P y := by
  have hJ : ContDiff ℝ ∞ (fun y => H.J (t,y)) :=
    contDiffOn_univ.mp (H.J_smooth.comp (f := fun y => (t,y))
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)
  have hpos : volume ≪ H.area t :=
    withDensity_absolutelyContinuous' hJ.continuous.measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun _ => (ENNReal.ofReal_pos.mpr (H.J_pos (ClosedData.mem ht))).ne')
  exact ⟨fun h => hpos.ae_le h,fun h => (withDensity_absolutelyContinuous _ _).ae_le h⟩

def axis (t : ℝ) (i : Fin 2) : TangentField X X := fun y => H.e t y i

theorem axis_regular (ht : t ∈ Icc 0 s) (i : Fin 2) :
    ContDiff ℝ ∞ (fun y => H.e t y i) :=
  contDiffOn_univ.mp ((H.parallel.smooth i).comp (f := fun y => (t,y))
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)

theorem axis_smooth (ht : t ∈ Icc 0 s) (i : Fin 2) :
    ContMDiff I (I).tangent ∞ (T% (H.axis t i)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (H.axis_regular ht i)

def omega (ht : t ∈ Icc 0 s) (i j k : Fin 2) (x : X) :=
  H.γ (t,x) ((H.γ_metric ht).cov (H.axis t i) (H.axis t k) x) (H.e t x j)

theorem omega_smooth (ht : t ∈ Icc 0 s) (i j k : Fin 2) :
    ContDiff ℝ ∞ (H.omega ht i j k) := by
  have hh := (H.γ_metric ht).toSmoothMetric
  have hv := hh.cov_smooth isOpen_univ (H.axis_smooth ht i).contMDiffOn
    (H.axis_smooth ht k).contMDiffOn
  exact contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp
    (smooth_pair hh isOpen_univ hv (H.axis_smooth ht j).contMDiffOn))

theorem omega_skew (ht : t ∈ Icc 0 s) (i j k : Fin 2) (x : X) :
    H.omega ht i j k x = -H.omega ht i k j x := by
  let g := (H.γ_metric ht).toSmoothMetric
  have hd (j) := (H.axis_smooth ht j).mdifferentiable (by simp) x
  have h := g.cov_compatible (H.axis t i) (hd k) (hd j)
  have he : (fun y => H.γ (t,y) (H.axis t k y) (H.axis t j y)) =
      fun _ => (if k = j then 1 else 0 : ℝ) := funext fun _ => H.parallel.ortho _ ht _ _ _
  erw [he, act, mvfderiv_const, zero_apply, (H.γ_metric ht).symm x (H.axis t k x)] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem axis_divergence (ht : t ∈ Icc 0 s) (i : Fin 2) (x : X) :
    (H.γ_metric ht).divergence (H.axis t i) x = ∑ j, H.omega ht j j i x := by
  have he : Observer.OrthoFrame (H.γ (t,x)).toBilinForm (H.e t x) :=
    H.parallel.ortho t ht x
  change LinearMap.trace ℝ X _ = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (H.e t x), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact (he.coord ((H.γ_metric ht).cov (H.axis t j) (H.axis t i) x) j).symm

end Setting
end Curvature.Optical.Hodge
