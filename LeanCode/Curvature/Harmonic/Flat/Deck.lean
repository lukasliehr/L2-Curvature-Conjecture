import Curvature.Harmonic.Flat.Local

/-!
# A deck transformation between two distinct lifts

Counting translates in `sc:harmonic:flat-development` starts with a
fixed-point-free affine isometry. Its construction only uses the two
local charts at a common image and uniqueness on connected domains.
-/

open Filter Metric Set
open scoped Topology
noncomputable section

namespace Curvature.Harmonic.Flat

variable {Y : Type*} [MetricSpace Y] {Φ : X → Y}

private theorem Local.precomp (hf : Local Φ univ) (A : X ≃ᵃⁱ[ℝ] X) : Local (Φ ∘ A) univ := by
  intro x _
  obtain ⟨r, hr, _, h⟩ := hf (A x) (mem_univ _)
  refine ⟨r, hr, subset_univ _, h.comp (fun y _ z _ => A.isometry.dist_eq y z) ?_⟩
  intro y hy
  rwa [mem_ball, A.isometry.dist_eq]

/-- Distinct lifts give a symmetry of the entire development, even
without assuming surjectivity of the development. -/
theorem Local.deck (hf : Local Φ univ) (hc : Charts Y) (h : ¬ Function.Injective Φ) :
    ∃ A : X ≃ᵃⁱ[ℝ] X, (∀ x, Φ (A x) = Φ x) ∧ ∀ x, A x ≠ x := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨u, v, huv, hne⟩ := h
  obtain ⟨r, hr, φ, _, hφ, _⟩ := hc (Φ u)
  have h₁ := ball_mem_nhds (Φ u) hr
  have h₂ : ball (Φ u) r ∈ 𝓝 (Φ v) := huv ▸ h₁
  obtain ⟨U, hU⟩ := hf.affine_chart (mem_univ u) hφ h₁
  obtain ⟨V, hV⟩ := hf.affine_chart (mem_univ v) hφ h₂
  let A := U.trans V.symm
  have hA : A u = v := by
    change V.symm (U u) = v
    have huv' : U u = V v := hU.eq_of_nhds.symm.trans ((congrArg φ huv).trans hV.eq_of_nhds)
    rw [huv', AffineIsometryEquiv.symm_apply_apply]
  have hnear : (Φ ∘ A) =ᶠ[𝓝 u] Φ := by
    have ht : Tendsto A (𝓝 u) (𝓝 v) := hA ▸ A.continuous.tendsto u
    have hfu := (hf.continuousAt (mem_univ u)).preimage_mem_nhds h₁
    have hfv := (hf.continuousAt (mem_univ v)).preimage_mem_nhds h₂
    filter_upwards [hfu, ht hfv, hU, hV.comp_tendsto ht] with x hx hx' hu hv
    apply hφ.injOn hx' hx
    change φ (Φ (A x)) = V (V.symm (U x)) at hv
    rw [hv, AffineIsometryEquiv.apply_symm_apply]
    exact hu.symm
  have hglobal : ∀ x, Φ (A x) = Φ x :=
    fun x => (hf.precomp A).eqOn hf hc isPreconnected_univ (mem_univ u) hnear (mem_univ x)
  refine ⟨A, hglobal, fun x hx => hne ?_⟩
  obtain ⟨δ, hδ, _, hδ'⟩ := hf x (mem_univ _)
  have hfix : A = AffineIsometryEquiv.refl ℝ X := by
    apply affine_ext (x := x)
    have hsub : A ⁻¹' ball x δ ∈ 𝓝 x :=
      A.continuous.continuousAt.preimage_mem_nhds (by rw [hx]; exact ball_mem_nhds x hδ)
    filter_upwards [hsub, ball_mem_nhds x hδ] with z hz hz' using hδ'.injOn hz hz' (hglobal z)
  rwa [hfix] at hA

end Curvature.Harmonic.Flat
