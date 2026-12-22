import Curvature.Exterior.Column.Reversed.Graphs
import Curvature.Registration.WaveHit.Terminal

/-!
# Transport of the whole open ball of labels

For `st:fd094-1:comparison` keep the same map and open set from the
small graph conclusion for every label of norm less than one. This
retains the stronger transport property when passing to a slab chart.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column.Reversed

open Registration
open Harmonic (X)
open Temporal (Leaf inclusion)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace TimeCut.Half M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {J : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M}
    {b : ℝ} {γ : BilinearField S X}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 b γ} {G : Target → Chart.Form Target}

theorem chart (hm : WaveHit.Model G 1) (hs : h.Smooth) (hl : ∀ p, lapse I g t p ≤ 1)
    {c : J} {e : OpenPartialHomeomorph (Leaf J t c) X} (hc : c.val = b)
    (hg : SmallGraph.Conclusion h (SmallGraph.cylinder 1 6) G e (1/100))
    (he : labels.source = (h.slice c) ⁻¹' e.source)
    (hχ : ∀ x ∈ labels.source, e (h.slice c x) = labels x) :
    ∃ U : WaveHit.SlabChart h G 1 labels, ∀ v ∈ Icc 0 b, ∀ x ∈ ball (0:X) 1,
      F (v,x) ∈ U.W ∧ ‖spatial U.Y (F (v,x))‖ < 2 := by
  obtain ⟨Y,W,hw,hy,hx,hi,hY,ht,hu,hd,h₀,h₁⟩ := hg
  have H (x) : (h.slice c x).val = F (b,x) := by rw [h.slice_apply,hc]
  have hw' (x) : F (b,x) ∈ W ↔ x ∈ labels.source ∧ labels x ∈ ball (0:X) 3 := by
    rw [← H x]
    change h.slice c x ∈ inclusion J t c ⁻¹' W ↔ _
    rw [hd]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hh : x ∈ labels.source := he.ge h₁
      exact ⟨hh,(hχ _ hh) ▸ (show e (h.slice c x) ∈ ball (0:X) 3 from h₂)⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨he.le hx,show e (h.slice c x) ∈ ball (0:X) 3 by rw [hχ _ hx]; exact hx'⟩
  have travel (x : X) (hx : x ∈ labels.source) (hx' : labels x ∈ ball (0:X) 1)
      (v : ℝ) (hv : v ∈ Icc 0 b) : F (v,x) ∈ W ∧ ‖spatial Y (F (v,x))‖ < 2 := by
    have hh := h₁ (h.slice c x) (he.le hx) (by rw [hχ _ hx]; exact hx') v hv
    have heq : h.param.label (h.slice c x).val = x := h.param.label_map c x
    rwa [heq] at hh
  refine ⟨⟨hm,hs,hl,W,Y,hw,hy,hx,hi,hY,fun p hp => (ht p hp).1,fun p hp => (ht p hp).2,
    hu,hw',?_,?_⟩,?_⟩
  · intro x hx
    have hh := (hw' x).mp hx
    rw [← H x] at hx ⊢
    rw [h₀ _ hx,hχ _ hh.1]
  · intro x hx hz
    exact travel x hx (by rw [hz]; simp)
  · intro v hv x hx
    exact travel x (ball_subset_ball (by norm_num : (1:ℝ) ≤ 5) hx) hx v hv

end Curvature.Exterior.Column.Reversed
