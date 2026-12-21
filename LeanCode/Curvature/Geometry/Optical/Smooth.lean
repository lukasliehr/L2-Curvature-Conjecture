import Curvature.Geometry.Optical.Evaluation
import Curvature.Geometry.Optical.Trace

/-!
# Smooth functions and contractions on open sets

The open domain in st:geometry:optical-def need not be the entire
manifold. No positivity is needed for raising indices in this file.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Atlas Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U W : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {q : ℕ} {F G : Field E M 0 q}
    {X Y : TangentField E M} {u : M → ℝ} {p : M}

local notation "I" => 𝓘(ℝ,E)

theorem smooth_pair (hg : SmoothMetric I g) (ho : IsOpen U) (hX : SmoothOn X U)
    (hY : SmoothOn Y U) : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun p => g p (X p) (Y p)) U := by
  have H (i : Fin 2) : SmoothOn (![X,Y] i) U := by fin_cases i; exact hX; exact hY
  refine (smooth_value (X := ![X,Y]) ho (regular_mono (smooth_metric hg (finBasis ℝ E))
    (subset_univ U)) H).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [ofFormField, value_bilinear]
  rfl

theorem smooth_gradient (hg : SmoothMetric I g) (ho : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ u U) : SmoothOn (gradient I g u) U := by
  letI := FiniteDimensional.complete ℝ E
  refine (regularOn_iff_coords (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω)) ho).mpr ?_
  intro χ hχ
  have hc : ContDiffOn ℝ ∞ (u ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left) inter_subset_right)
  have hi := (hg.chart_metric hχ).smooth_inverse.mono
    (show χ.target ∩ χ.symm ⁻¹' U ⊆ χ.target from inter_subset_left)
  refine (hi.clm_apply (hc.fderiv_of_isOpen (χ.isOpen_inter_preimage_symm ho) (by simp))).congr ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hz.1
  have hu' : x ∈ U := by
    have H : χ.symm (χ x) ∈ U := hz.2
    rwa [χ.left_inv hx] at H
  have H := (hg.chart_metric hχ).invertible _ (χ.map_source hx)
  apply H.injective
  rw [H.self_apply_inverse]
  have hD := ((hu.contMDiffAt (ho.mem_nhds hu')).mdifferentiableAt (by simp))
  have hχ' := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq hD hχ' (χ.left_inv hx)
  rw [mfderiv_eq_fderiv, χ.left_inv hx] at he
  ext v
  rw [coefficients_apply hχ hx, vectorCoords_apply hχ hx,
    ContinuousLinearEquiv.symm_apply_apply, hg.gradient_pairing, he]
  rfl

theorem smooth_action (hg : SmoothMetric I g) (ho : IsOpen U)
    (hX : SmoothOn X U) (hu : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ u U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (Curvature.act X u) U :=
  (smooth_pair hg ho (smooth_gradient hg ho hu) hX).congr fun x _ =>
    (hg.gradient_pairing u x (X x)).symm

theorem smooth_metricPair_on (hg : SmoothMetric I g) (ho : IsOpen U)
    (hF : RegularOn b ∞ F U) (hG : RegularOn b ∞ G U) :
    ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun p => metricPair (hg.flat p) 0 q (F p) (G p)) U := by
  intro p hp
  let c := chartAt E p
  have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hx : p ∈ c.source := mem_chart_source _ _
  let f := fun y => ∑ i : Index ι 0 q, ∑ j : Index ι 0 q,
    inChart b c F i.1 i.2 y * inChart b c G j.1 j.2 y *
      ∏ a, (Chart.gram (coefficients c g y) b)⁻¹ (i.2 a) (j.2 a)
  have hf : ContDiffOn ℝ ∞ f (c.target ∩ c.symm ⁻¹' U) := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((hF c hc _ _).mul (hG c hc _ _)).mul
      (contDiffOn_prod fun a _ => ((hg.chart_metric hc).smooth_inverse_entry b _ _).mono
        inter_subset_left)
  have hu : c p ∈ c.target ∩ c.symm ⁻¹' U :=
    ⟨c.map_source hx, show c.symm (c p) ∈ U by rwa [c.left_inv hx]⟩
  apply ContMDiffAt.contMDiffWithinAt
  refine ((hf.contDiffAt ((c.isOpen_inter_preimage_symm ho).mem_nhds hu)).comp_contMDiffAt
    (contMDiffAt_of_mem_maximalAtlas hc hx)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  rw [metricPair_components (coordinateBasis hc hy b) _ (hg.symm y)]
  simp only [Function.comp_apply, f, inChart_apply b hc hy, hg.gram_in_chart hc hy b,
    Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, one_mul]

end Curvature.Optical
