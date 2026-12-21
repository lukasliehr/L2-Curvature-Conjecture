import Curvature.Graph.Clock.Basic
import Curvature.WaveAtlas.Local.Basic

/-!
# Restricting the joint height to an open collar

For `st:a15-graph:ordered`, translate the real partial derivative
on a fixed spatial label into the time component used by the
intrinsic graph clock.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation Curvature.WaveAtlas.Local
noncomputable section

namespace Curvature.Graph.Ordered
open Harmonic (X)
local notation "I" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y]
    {J K : Opens ℝ} {f : J × Y → K} {U : Set ℝ} {H : ℝ × Y → ℝ}

omit [IsManifold I ∞ Y] in
theorem restrict_joint (h : ContMDiffOn A₄ R₁ ∞ H (U ×ˢ univ))
    (hJ : (J : Set ℝ) ⊆ U) (he : ∀ q : J × Y, (f q).val = H (q.1,q.2)) :
    ContMDiff A₄ R₁ ∞ f := by
  let L : J × Y → ℝ × Y := fun q => (q.1,q.2)
  have hL : ContMDiff A₄ A₄ ∞ L := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_subtype_val («I» := R₁) (U := J) (n := ∞)).prodMap contMDiff_id
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  rw [show (Subtype.val ∘ f) = H ∘ L from funext he]
  exact h.comp_contMDiff hL (fun w => ⟨hJ w.1.property,trivial⟩)

omit [IsManifold I ∞ Y] in
theorem speed_eq (hf : ContMDiff A₄ R₁ ∞ f) (s : J) (y : Y) {b : ℝ} {g : ℝ → ℝ}
    (he : ∀ r : J, (f (r,y)).val = g r) (hd : HasDerivAt g b s.val) :
    Clock.speed X f (s,y) = b := by
  let c := fun r : J => (r,y)
  have hc : ContMDiff R₁ A₄ ∞ c := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have ht : mfderiv R₁ A₄ c s (1:ℝ) = NormalFoliation.Data.timeField X (s,y) := by
    unfold c
    erw [modelWithCornersSelf_prod,mfderiv_prod_left («I» := R₁) (I' := I) (x₀ := s) (y₀ := y)]
    rfl
  have hh : ContMDiff A₄ R₁ ∞ (Clock.height f) := (ContMDiff.subtypeVal_comp_iff _ _).mpr hf
  have hi := (contMDiff_subtype_val («I» := R₁) (U := J) (n := ∞)).mdifferentiable (by simp) s
  have hv : mfderiv R₁ R₁ Subtype.val s = ContinuousLinearMap.id ℝ _ := mfderiv_extChartAt_self
  have h₁ := mfderiv_comp_apply s (hh.mdifferentiable (by simp) (c s))
    (hc.mdifferentiable (by simp) s) (1:ℝ)
  have h₂ : Clock.height f ∘ c = g ∘ Subtype.val := funext he
  rw [h₂,mfderiv_comp_apply s hd.differentiableAt.mdifferentiableAt hi,hv,
    mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv,ht] at h₁
  exact h₁.symm.trans (one_smul ℝ b)

end Curvature.Graph.Ordered
