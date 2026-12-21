import Curvature.Einstein.State.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Differentiating a family of bounded spatial jets in time

For `st:fd029-3:linear-step`, a time derivative in the supremum norm
preserves the spatial derivative identities. Restrict each difference
quotient to a spatial line and pass to the uniform limit of its derivative.
The time filter is taken within the interval, also at both endpoints.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every spatial coordinate derivative is another member of the
family, and every member is smooth as a curve in the supremum norm. -/
structure JetFamily (I : Set ℝ)
    (w : MultiIndex 3 → ℝ → Domain →ᵇ V) : Prop where
  smooth : ∀ α, ContDiffOn ℝ ∞ (w α) I
  line : ∀ t ∈ I, ∀ (α : MultiIndex 3) (i : Fin 3) (x : Domain) (r : ℝ),
    HasDerivAt (fun s : ℝ => w α t (x + s • axis i))
      (w (α + Mixed.unitIndex i) t (x + r • axis i)) r

variable {I : Set ℝ} {w : MultiIndex 3 → ℝ → Domain →ᵇ V} {f : Field V}

theorem BoundedJets.family (h : BoundedJets I ⊤ f) :
    ∃ w : MultiIndex 3 → ℝ → Domain →ᵇ V, JetFamily I w ∧
      ∀ α t, t ∈ I → ⇑(w α t) = jets α f t := by
  choose w hw he using h.bounded
  refine ⟨w,⟨hw,?_⟩,he⟩
  intro t ht α i x r
  simp only [he _ _ ht,jets]
  have hc := Mixed.smooth_derivs axis (h.smooth _ ht).contDiffOn isOpen_univ α
  have hd := ((contDiffOn_univ.mp hc).differentiable (by simp) (x + r • axis i)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • axis i) (axis i) r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (axis i)).const_add x
  rw [Mixed.derivs_step axis (h.smooth _ ht).contDiffOn isOpen_univ α i (mem_univ _)]
  exact hd.comp_hasDerivAt r hl

namespace JetFamily

theorem derivative (h : JetFamily I w) (hi : UniqueDiffOn ℝ I) :
    JetFamily I (fun α => derivWithin (w α) I) := by
  refine ⟨fun α => (h.smooth α).derivWithin hi (by simp),?_⟩
  intro t ht α i x r
  let L : Filter ℝ := 𝓝[I \ {t}] t
  have hL : L.NeBot := accPt_principal_iff_nhdsWithin.mp (hi _ ht).accPt
  let γ := fun s : ℝ => x + s • axis i
  have hu (β) : TendstoUniformly (fun u => ⇑(slope (w β) t u) ∘ γ)
      (⇑(derivWithin (w β) I t) ∘ γ) L :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp
        (((h.smooth β).differentiableOn (by simp) _ ht).hasDerivWithinAt))).comp γ
  refine hasDerivAt_of_tendstoUniformly (hu (α + Mixed.unitIndex i)) ?_
    (fun s => (hu α).tendsto_at s) r
  filter_upwards [show I \ {t} ∈ L from self_mem_nhdsWithin] with u hu'
  intro s
  simpa only [slope_def_module,Function.comp_apply,BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.sub_apply,γ] using!
    ((h.line u hu'.1 α i x s).sub (h.line t ht α i x s)).const_smul (u-t)⁻¹

end JetFamily
end Curvature.Einstein.Iteration
