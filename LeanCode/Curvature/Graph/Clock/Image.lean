import Curvature.Graph.Clock.Basic

/-!
# Ordered families give a single smooth diffeomorphism

For `st:fd030-3:clock`, take the open image with its subtype
charts. The construction also works for empty domains.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Clock

open NormalFoliation (Data time space)
open NormalFoliation.Data (timeField)

local notation "R" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {J I : Opens ℝ} {f : J × M → I}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)


namespace Ordered
variable (h : Ordered E f)
include h

omit [FiniteDimensional ℝ E] [IsManifold S ∞ M] in
theorem injective : Function.Injective (graphMap f) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ he
  change (f (s,x),x) = (f (t,y),y) at he
  obtain ⟨he,rfl⟩ := Prod.mk.inj he
  let c := chartAt ℝ s
  let a := fun u : J => (u,x)
  let g := height f ∘ a ∘ c.symm
  have ha : ContMDiff R A ∞ a := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have ha' (r : J) : mfderiv R A a r (1:ℝ) = timeField E (r,x) := by
    unfold a
    erw [modelWithCornersSelf_prod,mfderiv_prod_left (I := R) (I' := S) (x₀ := r) (y₀ := x)]
    rfl
  have hs : ∀ r : J, g r = (f (r,x)).val := by
    intro r
    have hr : r ∈ c.source := by rw [show c.source = univ from NormalFoliation.time_source s]; trivial
    change height f (a (c.symm (c r))) = _
    rw [c.left_inv hr]
    rfl
  have h₀ : ContMDiffOn R R ∞ c.symm (J : Set ℝ) := by
    rw [← NormalFoliation.time_target s]
    exact contMDiffOn_chart_symm
  have hg (r : ℝ) (hr : r ∈ J) : 0 < deriv g r := by
    have hd := (h₀.contMDiffAt (J.isOpen.mem_nhds hr)).mdifferentiableAt (by simp)
    have h₁ := ha.mdifferentiable (by simp) (c.symm r)
    have h₂ := h.height_smooth.mdifferentiable (by simp) (a (c.symm r))
    have h₃ : mfderiv R R Subtype.val (c.symm r) = ContinuousLinearMap.id ℝ _ :=
      mfderiv_extChartAt_self
    have hx : mfderiv R R c.symm r (1:ℝ) = (1:ℝ) := by
      have hh := mfderiv_comp_apply r ((contMDiff_subtype_val (I := R) (U := J)
        (n := ∞)).mdifferentiable (by simp) _) hd (1:ℝ)
      have hi : (Subtype.val ∘ c.symm) =ᶠ[𝓝 r] id := by
        filter_upwards [J.isOpen.eventually_mem hr] with u hu
        exact c.right_inv ((NormalFoliation.time_target s).symm.subset hu)
      rw [h₃,mfderiv_eq_fderiv,hi.fderiv_eq,fderiv_id] at hh
      exact hh.symm
    have hh := mfderiv_comp_apply r h₂ (h₁.comp _ hd) (1:ℝ)
    rw [mfderiv_eq_fderiv,mfderiv_comp_apply r h₁ hd,hx,ha'] at hh
    change fderiv ℝ g r 1 = speed E f (c.symm r,x) at hh
    exact (h.positive _).trans_eq hh.symm
  have hmono : StrictMonoOn g (J : Set ℝ) :=
    strictMonoOn_of_deriv_pos h.interval.convex
      ((h.height_smooth.continuous.comp ha.continuous).comp_continuousOn h₀.continuousOn)
      fun r hr => hg r (interior_subset hr)
  have he' : g s = g t := by rw [hs,hs,he]
  exact Prod.ext (Subtype.ext (hmono.injOn s.property t.property he')) rfl

def image (h : Ordered E f) : Opens (I × M) := h.local_diffeo.image

theorem image_eq : (h.image : Set (I × M)) = range (graphMap f) := rfl

def into (h : Ordered E f) (q : J × M) : h.image := ⟨graphMap f q,mem_range_self q⟩

theorem into_smooth : ContMDiff A A ∞ h.into :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp h.graph_smooth

def diffeo (h : Ordered E f) : (J × M) ≃ₘ^∞⟮A,A⟯ h.image := by
  have hb : Function.Bijective h.into := by
    refine ⟨fun _ _ he => h.injective (congrArg Subtype.val he),fun p => ?_⟩
    obtain ⟨q,hq⟩ := p.property
    exact ⟨q,Subtype.ext hq⟩
  have hd (q : J × M) : Function.Bijective (mfderiv A A h.into q) := by
    have h₁ : Function.Injective (mfderiv A A h.into q) := by
      intro u v huv
      apply (h.bijective_derivative q).1
      have he : mfderiv A A (graphMap f) q =
          (mfderiv A A Subtype.val (h.into q)).comp (mfderiv A A h.into q) :=
        mfderiv_comp q ((contMDiff_subtype_val (I := A) (U := h.image)
          (n := ∞)).mdifferentiable (by simp) _) (h.into_smooth.mdifferentiable (by simp) q)
      rw [he]
      exact congrArg (mfderiv A A Subtype.val (h.into q)) huv
    letI := tangent_finite A q
    letI := tangent_finite A (h.into q)
    exact ⟨h₁,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv A A h.into q).toLinearMap) (by rw [tangent_finrank,tangent_finrank])).mp h₁⟩
  exact IsLocalDiffeomorph.diffeomorphOfBijective
    (fun q => chart_inverse (by simp) h.into_smooth (hd q)) hb

theorem diffeo_apply (q : J × M) : (h.diffeo q).val = (f q,q.2) := rfl

end Ordered
end Curvature.Graph.Clock
