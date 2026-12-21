import Curvature.Introduction.Size.Jets

/-!
# Covariant iteration of the Ricci tensor

The all-order curvature convention uses multilinear maps in each
chart. Expanding one changed argument in a basis gives exactly the
lower-slot sum in the derivative of a tensor field.

See `st:zp-s001:initial-size`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Tensor Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {q : ℕ}

private theorem slot_expansion (b : Basis ι ℝ E) (B : E [×q]→L[ℝ] ℝ)
    (u : Fin q → ι) (i : Fin q) (w : E) :
    B (Function.update (b ∘ u) i w) =
      ∑ a, b.dualBasis a w * B (b ∘ Function.update u i a) := by
  let L := B.toMultilinearMap.toLinearMap (b ∘ u) i
  have he := congrArg L (b.sum_repr w)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [← show L w = B (Function.update (b ∘ u) i w) from rfl,← he]
  exact Finset.sum_congr rfl fun a _ => by rw [Function.comp_update,Basis.dualBasis_apply]; rfl

variable [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}

local notation "I" => 𝓘(ℝ,E)

omit [IsManifold I ∞ M] in
private theorem covDeriv_components (b : Basis ι ℝ E) (χ : OpenPartialHomeomorph M E)
    {F : Field E M 0 q} {A : E → E [×q]→L[ℝ] ℝ} {x : E} (hA : DifferentiableAt ℝ A x)
    (i : Fin 0 → ι) (j : Fin (q+1) → ι)
    (he : ∀ k, inChart b χ F i k =ᶠ[𝓝 x] fun y => A y (b ∘ k)) :
    covDeriv (christoffel (coefficients χ g)) A x (b ∘ j) =
      covarAt b g χ F x (b (j 0)) i (Fin.tail j) := by
  let u := Fin.tail j
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => E) ℝ (b ∘ u)
  have hd : fderiv ℝ (inChart b χ F i u) x = L.comp (fderiv ℝ A x) :=
    ((he u).fderiv_eq (𝕜 := ℝ)).trans (L.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  rw [covDeriv_apply, covarAt_apply, hd]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
  change A x (Function.update (b ∘ u) a _) = _
  rw [slot_expansion]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(he _).eq_of_nhds]
  rfl

namespace SmoothMetric

variable (hg : SmoothMetric 𝓘(ℝ,E) g)

theorem ricciJetTensor_preferred (b : Basis ι ℝ E) (a : M) (j : ℕ)
    (i : Fin 0 → ι) (k : Fin (2+j) → ι) {x : E} (hx : x ∈ (chartAt E a).target) :
    let G := coefficients (chartAt E a) g
    inChart b (chartAt E a) (hg.ricciJetTensor j) i k x =
      covJet (christoffel G) (covTwo (E := E) ∘ ricci G) j x (b ∘ k) := by
  obtain ⟨p,hp,rfl⟩ := (chartAt E a).surjOn hx
  letI := tangent_finite I p
  let χ := chartAt E a
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) a
  have hR : MetricRepresentative I g a p (coefficients χ g) χ.target :=
    ⟨by rwa [extChartAt_source],χ.map_source hp,hg.chart_metric hχ,
      fun _ h => (chartMetric_eq_coefficients g a h.2).symm⟩
  rw [inChart_apply b hχ hp,components_eq_evaluate,← covariant_apply,
    ricciJetTensor,LinearEquiv.apply_symm_apply,hg.ricciJet_eq
      (chartExtensions_of_smooth contMDiff_id) hR]
  have hv : (fun l => chartD I a p (coordinateBasis hχ hp b (k l))) = b ∘ k :=
    funext fun _ => (differential hχ hp).apply_symm_apply _
  intro G
  change covJet (christoffel G) (covTwo (E := E) ∘ ricci G) j (χ p)
    (fun l => chartD I a p (coordinateBasis hχ hp b (k l))) = _
  rw [hv]

theorem ricciJetTensor_succ (b : Basis ι ℝ E) (j : ℕ) :
    hg.ricciJetTensor (j+1) = covariantDerivative b hg (hg.ricciJetTensor j) := by
  letI := FiniteDimensional.complete ℝ E
  funext p
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source E p
  have hx := χ.map_source hp
  have H := hg.chart_metric hχ
  have hA := contDiffOn_covJet H.isOpen H.smooth_christoffel
    ((covTwo (E := E)).contDiff.comp_contDiffOn H.smooth_ricci) j
  apply (components (preferred b p) 0 (2 + j + 1)).injective
  funext ⟨i,k⟩
  rw [covariantDerivative,LinearEquiv.apply_symm_apply]
  have ht := hg.ricciJetTensor_preferred b p (j+1) i k hx
  rw [inChart_apply b hχ hp] at ht
  exact ht.trans (covDeriv_components b χ
    ((hA.contDiffAt (χ.open_target.mem_nhds hx)).differentiableAt (by simp)) i k
    (fun l => eventuallyEq_of_mem (χ.open_target.mem_nhds hx)
      fun _ hy => hg.ricciJetTensor_preferred b p j i l hy))

end SmoothMetric

open Harmonic (X)

namespace IsRiemannian

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {G : BilinearField 𝓘(ℝ,X) N} (h : IsRiemannian 𝓘(ℝ,X) G)

theorem covJets_ricci (j : ℕ) :
    h.covJets (h.regular_ricciJetTensor (chartExtensions_of_smooth contMDiff_id)
      Initial.basis 0) j = h.ricciJetTensor j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [covJets_succ,ih,h.ricciJetTensor_succ Initial.basis]

end IsRiemannian
end Curvature
