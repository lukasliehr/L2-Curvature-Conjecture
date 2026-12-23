import Curvature.Showcase.Data.Metric
import Curvature.Registration.CommonStrip

/-!
# Uniqueness of the fields in the labels

Two smooth admissible normalized maximal developments of one labelled datum have the same lapse,
metrics and second forms at all common times, provided that at every common time except the last one
of them has a finite size of order one. Hence fields that represent the two developments agree
there. The spacetimes may lie in different universes.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z v' w' z'

namespace Curvature.Showcase.Result

theorem fields_unique {D : MaximalData.{u}} (𝒟 : SmoothDevelopment.{u,v,w,z} D)
    (𝒟' : SmoothDevelopment.{u,v',w',z'} D) {T T' : ℝ} {n n' : ℝ → D.M → ℝ}
    {γ γ' : ℝ → Metric D.M} {κ κ' : ℝ → Tensor2 D.M}
    (R : Represents (S := D.M) 𝒟.dev.space 𝒟.dev.product T n γ κ)
    (R' : Represents (S := D.M) 𝒟'.dev.space 𝒟'.dev.product T' n' γ' κ')
    (hf : 𝒟.dev.CommonFiniteness 𝒟'.dev) {s : ℝ} (hs : s ∈ Icc 0 (min T T')) :
    n' s = n s ∧ γ' s = γ s ∧ κ' s = κ s := by
  have h₁ : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  have h₂ : s ∈ Icc 0 T' := ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  have hc : s ∈ (𝒟.J.common 𝒟'.J).carrier := ⟨R.carrier.ge h₁,R'.carrier.ge h₂⟩
  obtain ⟨hg,hn⟩ := 𝒟.dev.common_product 𝒟'.dev 𝒟.clock 𝒟.admissible 𝒟'.clock 𝒟'.admissible hf s hc
  have hk := 𝒟.dev.common_second 𝒟'.dev 𝒟.clock 𝒟.admissible 𝒟'.clock 𝒟'.admissible hf s hc
  refine ⟨funext fun x => ?_,metric_ext ?_,?_⟩
  · exact (R'.lapse s h₂ x).symm.trans ((hn x).symm.trans (R.lapse s h₁ x))
  · exact (R'.metric s h₂).symm.trans (hg.symm.trans (R.metric s h₁))
  · exact (R'.second s h₂).symm.trans (hk.symm.trans (R.second s h₁))

end Curvature.Showcase.Result
