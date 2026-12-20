import Curvature.DivCurl.Differential
import Curvature.DivCurl.Notation.Components
import Curvature.Geometry.RicciFrames
import Curvature.Tensor.MetricField

/-!
# Spatial curvature and scalar differentials

Definition 135.1 (`st:weighted-divcurl:notation`). Riemannian orthonormal
frames give unsigned traces. A scalar differential changes coordinates
by the actual tangent transition and is continuous in every chart.
-/

open Filter Module Set IsManifold
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

local notation "I" => 𝓘(ℝ, E)

variable {u : M → ℝ} {χ ψ : OpenPartialHomeomorph M E} {p : M}

theorem cutoff_differential (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (v : E) :
    fderiv ℝ (u ∘ χ.symm) (χ p) v = mfderiv I 𝓘(ℝ) u p ((differential hχ hp).symm v) := by
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp (χ p) (hu.mdifferentiable one_ne_zero _) hd
  rw [mfderiv_eq_fderiv, χ.left_inv hp] at he
  rw [he]
  rfl

theorem cutoff_differential_change (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hψ : ψ ∈ maximalAtlas I ∞ M) (hq : p ∈ ψ.source) (v : E) :
    fderiv ℝ (u ∘ χ.symm) (χ p) v =
      fderiv ℝ (u ∘ ψ.symm) (ψ p) (fderiv ℝ (ψ ∘ χ.symm) (χ p) v) := by
  rw [cutoff_differential hu hχ hp, cutoff_differential hu hψ hq,
    transition_apply hχ hp hψ hq, ContinuousLinearEquiv.symm_apply_apply]

theorem continuous_cutoff_coordinates (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContinuousOn (fderiv ℝ (u ∘ χ.symm)) χ.target := by
  have h : ContDiffOn ℝ 1 (u ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le (by simp)))
  exact h.continuousOn_fderiv_of_isOpen χ.open_target le_rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

/-- An ordered three-frame at a point in a spatial manifold. -/
abbrev Frame (_hg : IsRiemannian I g) (p : M) :=
  {b : Basis Spatial ℝ (TangentSpace I p) // Observer.OrthoFrame (g p).toBilinForm b}

theorem frame_nonempty (hd : finrank ℝ E = 3) (p : M) : Nonempty (Frame hg p) := by
  letI := tangent_finite I p
  obtain ⟨b, hb⟩ := exists_ortho_frame (B := (g p).toBilinForm) (hg.symm p)
    (hg.positive p) ((tangent_finrank («I» := I) p).trans hd)
  exact ⟨⟨b, hb⟩⟩

def curvature (b : Frame hg p) : FourArray Spatial := fun i j k l =>
  hg.four p (b.val i) (b.val j) (b.val k) (b.val l)

def ricci (b : Frame hg p) : Block :=
  Matrix.of fun j l => hg.ricciValue p (b.val j) (b.val l)

theorem curvature_apply (b : Frame hg p) (i j k l : Spatial) :
    curvature hg b i j k l =
      g p (hg.mixed p (b.val i) (b.val j) (b.val l)) (b.val k) := hg.lower_mixed _ _ _ _

theorem traces (b : Frame hg p) :
    ricci hg b = spatialRicci (curvature hg b) ∧ hg.scalar p = (ricci hg b).trace := by
  have h := hg.signed_traces (p := p) (b := b.val) (ε := fun _ => 1)
    (fun _ => one_mul _) b.property
  constructor
  · ext j l
    simpa only [one_mul] using! h.1 (b.val j) (b.val l)
  · simpa only [one_mul] using! h.2

theorem tensorNorm_components {r s : ℕ} (b : Frame hg p) (F : Tensor.Field E M r s) :
    hg.tensorNorm (F p) = arrayNorm (Tensor.components b.val r s (F p)) :=
  tensorNorm_eq_arrayNorm (b := b.val) (L := hg.flat p) (fun i j => b.property i j) _

/-- Finite extended norm and measurable length express real tensor `Lᵖ`
membership with respect to the completed measure. -/
def TensorMemLp [MeasurableSpace M] {r s : ℕ} (μ : MeasureTheory.Measure M) (p : ENNReal)
    (F : Tensor.Field E M r s) : Prop :=
  Measurable (fun x => hg.tensorNorm (F x)) ∧
  Spatial.extendedNorm μ p Set.univ (fun x => hg.tensorNorm (F x)) < ⊤

/-- For a scalar differential the operator norm for the tangent metric
is exactly the ordered square-sum length of the three components. -/
theorem differentialNorm_sq (u : M → ℝ) (b : Frame hg p) :
    hg.differentialNorm u p ^ 2 = ∑ i, (show ℝ from mfderiv I 𝓘(ℝ) u p (b.val i)) ^ 2 := by
  letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := hg.tangentMetric
  let D : TangentSpace I p →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) u p
  let v := (hg.flat p).symm D.toLinearMap
  have he (z : TangentSpace I p) : g p v z = D z := hg.sharp_apply D.toLinearMap z
  have hd : D = innerSL ℝ v := by
    ext z
    rw [innerSL_apply_apply, ← he]
    rw [← hg.bundleMetric_inner]
    rfl
  have heq : hg.differentialNorm u p = ‖D‖ := by
    unfold IsRiemannian.differentialNorm
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun z => ?_
      rw [norm_tangentSpace_vectorSpace]
      exact D.le_opNorm z
    · refine D.opNorm_le_bound (norm_nonneg (mfderiv I 𝓘(ℝ) u p)) fun z => ?_
      have hh := (mfderiv I 𝓘(ℝ) u p).le_opNorm z
      rw [norm_tangentSpace_vectorSpace] at hh
      exact hh
  rw [heq]
  change ‖D‖ ^ 2 = ∑ i, D (b.val i) ^ 2
  rw [hd, innerSL_apply_norm, ← real_inner_self_eq_norm_sq]
  have hi : inner ℝ v v = g p v v := by rw [← hg.bundleMetric_inner]; rfl
  rw [hi]
  have h := b.property.squared v
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← b.property.coord, ← hd, ← he]
  rfl

end Curvature.DivCurl
