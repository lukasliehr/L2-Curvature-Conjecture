import Curvature.Geometry.ExitLength
import Curvature.Green.Ends

/-!
# Closed tails in a single comparable end

For `st:green:proper-comparison`, move the end coordinate of the
starting point to zero. A closed coordinate ball of any strictly
smaller radius than the gap to the inner sphere remains inside the
chart. The first-exit length estimate applies to this translated
chart. No compact-core hypothesis or completeness is needed.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green
open Harmonic (X)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {R₀ R Λ : ℝ}

def closedTail (χ : OpenPartialHomeomorph M X) (R : ℝ) : Set M :=
  {x | x ∈ χ.source ∧ R ≤ ‖χ x‖}

private theorem translated (hχ : χ ∈ maximalAtlas I ∞ M) (g : BilinearField I M)
    (z : X) :
    ∃ ψ : OpenPartialHomeomorph M X, ψ ∈ maximalAtlas I ∞ M ∧ ψ.source = χ.source ∧
      (∀ p, ψ p = χ p - z) ∧ (∀ y : X, y ∈ ψ.target ↔ y + z ∈ χ.target) ∧
      ∀ y ∈ ψ.target, Atlas.coefficients ψ g y = Atlas.coefficients χ g (y+z) := by
  let ψ := χ.transHomeomorph (Homeomorph.subRight z)
  have he : ⇑ψ.symm = χ.symm ∘ (fun y => y+z) := rfl
  have ha : ψ ∈ maximalAtlas I ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    have H : ContDiff ℝ ∞ (fun x : X => x-z) := contDiff_id.sub contDiff_const
    have J : ContDiff ℝ ∞ (fun x : X => x+z) := contDiff_id.add contDiff_const
    refine ⟨H.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hχ),?_⟩
    rw [he]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp J.contMDiff.contMDiffOn Subset.rfl
  refine ⟨ψ,ha,rfl,fun _ => rfl,fun _ => Iff.rfl,fun y hy => ?_⟩
  have hm : y+z ∈ χ.target := hy
  have hD : HasFDerivAt (fun x => x+z) (ContinuousLinearMap.id ℝ X) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).add_const z)
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hχ hm).mdifferentiableAt (by simp)
  unfold Atlas.coefficients
  rw [he,mfderiv_comp (f := fun x => x+z) y hd hD.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hD.fderiv]
  rfl

section Comparison
variable [T2Space M] [PreconnectedSpace M]
    (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (ht : χ.target = (exterior R₀ : Set X))
    (hΛ : Comparison g χ χ.source Λ) (hR : R₀ < R)
include hχ ht hΛ hR

omit hR in
theorem proper_comparison_dist {p q : M} (hp : p ∉ χ.source) (hq : q ∈ closedTail χ R) :
    Λ ^ (-(1/2:ℝ)) * (R-R₀) ≤ hg.dist p q := by
  let m := (Real.sqrt Λ)⁻¹
  have hm : 0 < m := inv_pos.mpr (Real.sqrt_pos.mpr hΛ.positive)
  rw [Real.rpow_neg hΛ.positive.le,← Real.sqrt_eq_rpow]
  by_contra! h
  have h' : hg.dist q p < m * (R-R₀) := by
    unfold IsRiemannian.dist at *
    rw [hg.edist_comm]
    exact h
  obtain ⟨P,hP⟩ := hg.exists_length_lt h'
  obtain ⟨a,ha,hb⟩ := exists_between ((div_lt_iff₀ hm).mpr
    (show hg.length P < (R-R₀)*m by rwa [mul_comm]))
  have ha' : 0 < a := (div_nonneg (hg.length_nonneg P) hm.le).trans_lt ha
  obtain ⟨ψ,hψ,hs,he,hT,hc⟩ := translated hχ g (χ q)
  have hsub : closedBall (0:X) a ⊆ ψ.target := by
    intro y hy
    rw [hT,ht]
    change R₀ < ‖y+χ q‖
    have hh := norm_sub_le (y+χ q) y
    rw [add_sub_cancel_left] at hh
    linarith [hq.2,mem_closedBall_zero_iff.mp hy]
  have hlow (y) (hy : y ∈ ball (0:X) a) (v : X) :
      m^2 * ‖v‖^2 ≤ Atlas.coefficients ψ g y v v := by
    have hy' := hsub (ball_subset_closedBall hy)
    have hy'' : y+χ q ∈ χ '' χ.source := by
      rw [χ.image_source_eq_target]
      exact (hT y).mp hy'
    rw [hc _ hy',show m^2 = Λ⁻¹ by unfold m; rw [inv_pow,Real.sq_sqrt hΛ.positive.le]]
    exact (hΛ.bound _ hy'' v).1
  have hq' : q ∈ ψ.source := hs.symm.subset hq.1
  have hq0 : ψ q = 0 := (he q).trans (sub_self _)
  have hh := (hg.exit_length hψ hm hsub hlow hq' (by rwa [hq0,norm_zero]) P).1
    (fun h => hp (hs.subset (by rw [← P.finish]; exact (h (right_mem_Icc.mpr zero_le_one)).1)))
  rw [hq0,norm_zero,sub_zero,mul_comm] at hh
  exact ((div_lt_iff₀ hm).mp ha).not_ge hh

include hg in
theorem proper_comparison : IsClosed (closedTail χ R) ∧
    ∀ q ∈ closedTail χ R, ∀ p ∉ χ.source, Λ ^ (-(1/2:ℝ)) * (R-R₀) ≤ hg.dist p q := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),fun _ hq _ hp =>
    proper_comparison_dist hg hχ ht hΛ hp hq⟩
  intro p hp
  by_cases hm : p ∈ χ.source
  · have hh : ‖χ p‖ < R := lt_of_not_ge (fun h => hp ⟨hm,h⟩)
    filter_upwards [(χ.continuousAt hm).norm.eventually (gt_mem_nhds hh)] with q hq
    exact fun h => (show ‖χ q‖ < R from hq).not_ge h.2
  let r := Λ ^ (-(1/2:ℝ)) * (R-R₀)
  have hr : 0 < r := mul_pos (Real.rpow_pos_of_pos hΛ.positive _) (sub_pos.mpr hR)
  have ho : IsOpen {q | hg.dist p q < r} := by
    rw [← hg.spatialBall_connected]
    exact hg.isOpen_spatialBall _ _
  have hx : hg.dist p p < r := by
    letI := hg.emetric
    change (edist p p).toReal < r
    simpa using hr
  filter_upwards [ho.mem_nhds hx] with q hq
  exact fun h => (proper_comparison_dist hg hχ ht hΛ hm h).not_gt hq

end Comparison

variable [T2Space M] (hg : IsRiemannian I g)
theorem AEEnds.closed_tail [ConnectedSpace M] [SecondCountableTopology M]
    {n : ℕ} (A : AEEnds hg n R₀ Λ) (i : Fin n) (hr : R₀ < R) :
    IsClosed (closedTail (A.chart i) R) ∧
    ∀ q ∈ closedTail (A.chart i) R, ∀ p ∉ (A.chart i).source,
      Λ ^ (-(1/2:ℝ)) * (R-R₀) ≤ hg.dist p q :=
  proper_comparison hg (A.atlas i) (A.target i) (A.comparison i) hr

end Curvature.Green
