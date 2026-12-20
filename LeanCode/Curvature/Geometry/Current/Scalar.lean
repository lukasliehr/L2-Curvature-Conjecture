import Curvature.Geometry.Current.Divergence
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Scalar derivatives in a normal frame at an included point

Commutation is proved on the actual extended chart target, including at a face.
-/

open Filter Module Set IsManifold Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Current

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {p a : M} {f : M → ℝ} {Y X : ∀ q : M, TangentSpace I q}

def scalarAlong (I : ModelWithCorners ℝ E H) (X : ∀ q : M, TangentSpace I q) (f : M → ℝ)
    (q : M) : ℝ := mvfderiv I f q (X q)

theorem scalar_entry_deriv_at (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p)
    (hp : p ∈ (extChartAt I a).source) (u : TangentSpace I p) :
    fderivWithin ℝ (f ∘ (extChartAt I a).symm) (extChartAt I a).target (extChartAt I a p)
      (chartD I a p u) = mvfderiv I f p u := by
  let χ := extChartAt I a
  have ht := χ.map_source hp
  have hr := extChartAt_target_subset_range a ht
  have hdf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (χ.symm (χ p)) := by rwa [χ.left_inv hp]
  have hi := mdifferentiableWithinAt_extChartAt_symm ht
  have hd := (hdf.comp_mdifferentiableWithinAt _ hi).differentiableWithinAt
  have he := mfderiv_comp_mfderivWithin _ hdf hi (I.uniqueMDiffOn _ hr)
  rw [mfderivWithin_eq_fderivWithin, χ.left_inv hp] at he
  rw [fderivWithin_subset (extChartAt_target_subset_range a)
    (uniqueDiffOn_extChartAt_target a _ ht) hd, he]
  exact congrArg (mvfderiv I f p)
    (DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hp) u)

omit [IsManifold I ∞ M] in
theorem scalar_entry_smooth (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p) :
    ContDiffWithinAt ℝ ∞ (f ∘ (extChartAt I p).symm) (extChartAt I p).target (extChartAt I p p) := by
  have H : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f ((extChartAt I p).symm (extChartAt I p p)) :=
    by rwa [extChartAt_to_inv]
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp
    (H.comp_contMDiffWithinAt _ (contMDiffWithinAt_extChartAt_symm_target_self p))

theorem scalar_entry_along (hf : ∀ᶠ q in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, ℝ) f q)
    (Y : ∀ q : M, TangentSpace I q) :
    let χ := extChartAt I p
    (scalarAlong I Y f ∘ χ.symm) =ᶠ[𝓝[χ.target] (χ p)]
      (fun z => fderivWithin ℝ (f ∘ χ.symm) χ.target z (vectorEntry I p Y z)) := by
  let χ := extChartAt I p
  have hl : Tendsto χ.symm (𝓝[χ.target] (χ p)) (𝓝 p) := by
    have H := (continuousOn_extChartAt_symm p) (χ p) (mem_extChartAt_target p)
    change Tendsto χ.symm (𝓝[χ.target] (χ p)) (𝓝 (χ.symm (χ p))) at H
    rw [χ.left_inv (mem_extChartAt_source p)] at H
    exact H
  filter_upwards [self_mem_nhdsWithin, hl.eventually hf] with z hz h
  obtain ⟨q, hq, rfl⟩ := χ.surjOn hz
  change MDifferentiableAt I 𝓘(ℝ, ℝ) f (χ.symm (χ q)) at h
  rw [χ.left_inv hq] at h
  dsimp only [Function.comp_apply]
  rw [χ.left_inv hq, vectorEntry_apply hq, scalar_entry_deriv_at h hq]
  rfl

theorem scalarAlong_mdiff (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p)
    (hf' : ∀ᶠ q in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, ℝ) f q)
    (hY : MDifferentiableAt I I.tangent (T% Y) p) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (scalarAlong I Y f) p := by
  have ht := mem_extChartAt_target (I := I) p
  have hd := ((scalar_entry_smooth hf).fderivWithin_right (uniqueDiffOn_extChartAt_target p)
    (m := ∞) (by simp) ht).differentiableWithinAt (by simp)
  have he := scalar_entry_along hf' Y
  have hu := (hd.clm_apply (vector_entry_diff hY)).congr_of_eventuallyEq
    he (he.eq_of_nhdsWithin ht)
  apply mdifferentiableWithinAt_univ.mp
  apply DifferentiableWithinAt.mdifferentiableWithinAt_of_comp_extChartAt_symm
  simp only [preimage_univ, univ_inter]
  exact hu.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin p)

variable [FiniteDimensional ℝ E] {g : BilinearField I M}

theorem normal_entry_deriv (hg : SmoothMetric I g)
    (hX : hg.vectorDerivative X p = 0) (u : TangentSpace I p) :
    fderivWithin ℝ (vectorEntry I p X) (extChartAt I p).target (extChartAt I p p)
      (chartD I p p u) +
    christoffel (hg.representative p) (extChartAt I p p) (chartD I p p u)
      (chartD I p p (X p)) = 0 := by
  have h := DFunLike.congr_fun hX u
  apply (chartD_invertible I (mem_extChartAt_source p)).inverse.injective
  rw [map_zero]
  exact h

theorem normal_commute (hg : SmoothMetric I g)
    (hX : MDifferentiableAt I I.tangent (T% X) p) (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (hx : hg.vectorDerivative X p = 0) (hy : hg.vectorDerivative Y p = 0)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p)
    (hf' : ∀ᶠ q in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, ℝ) f q) :
    scalarAlong I X (scalarAlong I Y f) p = scalarAlong I Y (scalarAlong I X f) p := by
  obtain ⟨_, hP⟩ := hg.representative_spec p
  let χ := extChartAt I p
  have ht := mem_extChartAt_target (I := I) p
  have hs : χ p ∈ closure (interior χ.target) := by
    have H := extChartAt_mem_closure_interior (I := I)
      (show p ∈ closure (interior (univ : Set M)) by simp) (mem_extChartAt_source p)
    simpa only [preimage_univ, univ_inter, inter_univ] using H
  have hB : lieBracketWithin ℝ (vectorEntry I p X) (vectorEntry I p Y) χ.target (χ p) = 0 := by
    simp only [lieBracketWithin_eq]
    rw [vectorEntry_apply (mem_extChartAt_source p),
      vectorEntry_apply (mem_extChartAt_source p), sub_eq_zero]
    have h₁ := normal_entry_deriv hg hy (X p)
    have h₂ := normal_entry_deriv hg hx (Y p)
    rw [hP.metric.christoffel_symm hP.mem] at h₂
    exact add_right_cancel (h₁.trans h₂.symm)
  have he := fderivWithin_apply_lieBracket (scalar_entry_smooth hf)
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    (uniqueDiffOn_extChartAt_target p) hs ht (vector_entry_diff hY) (vector_entry_diff hX)
  have hy' := scalar_entry_along hf' Y
  have hx' := scalar_entry_along hf' X
  rw [hB, map_zero, ← hy'.fderivWithin_eq (hy'.eq_of_nhdsWithin ht),
    ← hx'.fderivWithin_eq (hx'.eq_of_nhdsWithin ht), vectorEntry_apply (mem_extChartAt_source p),
    vectorEntry_apply (mem_extChartAt_source p), scalar_entry_deriv (scalarAlong_mdiff hf hf' hY),
    scalar_entry_deriv (scalarAlong_mdiff hf hf' hX)] at he
  exact sub_eq_zero.mp he.symm

end Curvature.Current
