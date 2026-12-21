import Curvature.Geometry.Ambient
import Curvature.Geometry.CapJets

/-!
# Composition of smooth representatives in charts

For `st:xb-208:smooth-composition` the local extensions and their
derivatives are defined on open neighbourhoods in the full model
spaces. Their restrictions may have points on one or several faces.
The composition uses the same given representatives throughout.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Changing the total maps outside their open domains leaves the germ
of their composite unchanged. -/
theorem composition_germ {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {x : α} {U : Set α} {V : Set β} {f f' : α → β} {g g' : β → γ}
    (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 (f x)) (hf : ContinuousAt f x)
    (he : EqOn f f' U) (he' : EqOn g g' V) : g ∘ f =ᶠ[𝓝 x] g' ∘ f' := by
  filter_upwards [hu,hf.preimage_mem_nhds hv] with y hy hy'
  rw [Function.comp_apply,Function.comp_apply,← he hy]
  exact he' hy'

theorem smooth_chart_composition {P : Set E} {Q : Set F}
    (f : P → Q) (g : Q → G) (x : P) {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) (hx : x.val ∈ U) (hy : (f x).val ∈ V)
    {φ : E → F} {ψ : F → G} (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hf : ∀ a : P, a.val ∈ U → φ a.val = (f a).val)
    (hg : ∀ b : Q, b.val ∈ V → ψ b.val = g b) :
    (∃ W : Set E, IsOpen W ∧ x.val ∈ W ∧ ContDiffOn ℝ ∞ (ψ ∘ φ) W ∧
      ∀ a : P, a.val ∈ W → (ψ ∘ φ) a.val = g (f a)) ∧
    HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ (f x).val).comp (fderiv ℝ φ x.val)) x.val ∧
    fderiv ℝ (ψ ∘ φ) x.val = (fderiv ℝ ψ (f x).val).comp (fderiv ℝ φ x.val) ∧
    ∀ (φ' : E → F) (ψ' : F → G), EqOn φ φ' U → EqOn ψ ψ' V →
      ψ ∘ φ =ᶠ[𝓝 x.val] ψ' ∘ φ' := by
  have ha := hU.mem_nhds hx
  have hb : V ∈ 𝓝 (φ x.val) := by rw [hf x hx]; exact hV.mem_nhds hy
  have hd := (hφ.contDiffAt ha).differentiableAt (by simp)
  have he := ((hψ.contDiffAt hb).differentiableAt (by simp)).hasFDerivAt.comp x.val hd.hasFDerivAt
  rw [hf x hx] at he
  exact ⟨smoothLocalComposition f (fun y => (⟨g y,mem_univ _⟩ : (univ : Set G))) x
    hU hV hx hy hφ hψ hf hg,he,he.fderiv,fun _ _ => composition_germ ha hb hd.continuousAt⟩

variable {H K L M N O : Type*} [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace O]
    [ChartedSpace H M] [ChartedSpace K N] [ChartedSpace L O]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {A : ModelWithCorners ℝ G L}
    {f : M → N} {g : N → O} {p a : M} {b : N} {c : O}
    {φ : E → F} {ψ : F → G} {U : Set E} {V : Set F}

theorem ChartRepresentative.comp (B : ChartRepresentative J A g b c (f p) ψ V)
    (D : ChartRepresentative I J f a b p φ U) (ha : p ∈ (extChartAt I a).source) :
    ChartRepresentative I A (g ∘ f) a c p (ψ ∘ φ) (U ∩ φ ⁻¹' V) := by
  have hm (x) (hx : x ∈ (extChartAt I a).source) (hu : extChartAt I a x ∈ U ∩ φ ⁻¹' V) :
      extChartAt J b (f x) ∈ V := by rw [← D.agrees x hx hu.1]; exact hu.2
  refine ⟨D.smooth.continuousOn.isOpen_inter_preimage D.isOpen B.isOpen,
    ⟨D.mem,?_⟩,B.smooth.comp (D.smooth.mono inter_subset_left) inter_subset_right,
    fun x hx hu => B.mapsTo _ (D.mapsTo x hx hu.1) (hm x hx hu),?_⟩
  · rw [mem_preimage,D.agrees p ha D.mem]
    exact B.mem
  · intro x hx hu
    rw [Function.comp_apply,D.agrees x hx hu.1,B.agrees _ (D.mapsTo x hx hu.1) (hm x hx hu)]
    rfl

theorem HasChartExtensions.comp (hg : HasChartExtensions J A g) (hf : HasChartExtensions I J f) :
    HasChartExtensions I A (g ∘ f) := by
  intro p a c hp hc
  have hb := mem_extChartAt_source (I := J) (f p)
  obtain ⟨φ,U,D⟩ := hf p a (f p) hp hb
  obtain ⟨ψ,V,B⟩ := hg (f p) (f p) c hb hc
  exact ⟨_,_,B.comp D hp⟩

end Curvature
