import Curvature.Strategy.Restrict.Leaf
import Curvature.Strategy.Adjoint

/-!
# Tests on the restriction

For `st:strategyoftheproof:setting`. An interior compact smooth test of the restriction
extends by zero to a test of the original slab: near its support the inclusion has a smooth
inverse, and elsewhere the extension vanishes. The formal adjoints agree under restriction.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature

/-- A function that vanishes near a point is smooth there. -/
theorem ScalarRepresentative.of_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {v : M → ℝ} {p a : M} (h : ∀ᶠ q in 𝓝 p, v q = 0) (hp : p ∈ (extChartAt I a).source) :
    ∃ τ D, ScalarRepresentative I v a p τ D := by
  have hc : Tendsto (extChartAt I a).symm (𝓝[(extChartAt I a).target] extChartAt I a p) (𝓝 p) := by
    have := (continuousOn_extChartAt_symm (I := I) a) _ ((extChartAt I a).map_source hp)
    rwa [ContinuousWithinAt,(extChartAt I a).left_inv hp] at this
  obtain ⟨D,ho,hm,hD⟩ := mem_nhdsWithin.mp (hc h)
  refine ⟨fun _ => 0,D,ho,hm,contDiffOn_const,fun z hz hz' => ?_⟩
  have := hD ⟨hz',(extChartAt I a).map_source hz⟩
  rw [mem_preimage,(extChartAt I a).left_inv hz] at this
  exact (show v z = 0 from this).symm

namespace Strategy.Slab

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- Extension by zero of a function on the restriction. -/
def extend (v : (S.restrict h₀ hs).M → ℝ) : S.M → ℝ := Function.extend (S.inc h₀ hs) v 0

theorem extend_inc (v : (S.restrict h₀ hs).M → ℝ) (p : (S.restrict h₀ hs).M) :
    S.extend h₀ hs v (S.inc h₀ hs p) = v p :=
  (S.inc_injective h₀ hs).extend_apply v (0 : S.M → ℝ) p

theorem extend_support (v : (S.restrict h₀ hs).M → ℝ) :
    tsupport (S.extend h₀ hs v) ⊆ S.inc h₀ hs '' tsupport v := by
  refine closure_minimal (fun p hp => ?_)
    ((S.inc_embedding h₀ hs).isClosedMap _ (isClosed_tsupport v))
  by_cases h : ∃ q, S.inc h₀ hs q = p
  · obtain ⟨q,rfl⟩ := h
    rw [Function.mem_support,S.extend_inc h₀ hs] at hp
    exact ⟨q,subset_tsupport v hp,rfl⟩
  · exact absurd (Function.extend_apply' v (0 : S.M → ℝ) p h) hp

/-- The inclusion maps the open prefixes onto each other. -/
theorem inc_inner {r : ℝ} {p : (S.restrict h₀ hs).M} :
    S.inc h₀ hs p ∈ S.inner r ↔ p ∈ (S.restrict h₀ hs).inner r := Iff.rfl

variable {S}

theorem extend_smooth {r : ℝ} (hr : r ≤ s) {v : (S.restrict h₀ hs).M → ℝ}
    (hv : (S.restrict h₀ hs).Test r v) : SmoothScalar A₄ (S.extend h₀ hs v) := by
  intro p a hp
  by_cases h : p ∈ S.inner r
  · let C := S.cutting h₀ hs
    letI := C.charts
    have hc : p ∈ S.cut s := ⟨h.1.le,(h.2.trans_le hr).le⟩
    let q : (S.restrict h₀ hs).M := ⟨p,hc⟩
    obtain ⟨f,U,hU,hm,hf,he⟩ := C.forward q q a (mem_extChartAt_source _) hp
    obtain ⟨τ,D,H⟩ := hv.smooth q q (mem_extChartAt_source _)
    obtain ⟨c,W,K⟩ := S.maximal.clock p a hp
    let V := (U ∩ f ⁻¹' D) ∩ (W ∩ c ⁻¹' Ioo 0 r)
    have hV : IsOpen V := (hf.continuousOn.isOpen_inter_preimage hU H.isOpen).inter
      (K.smooth.continuousOn.isOpen_inter_preimage K.isOpen isOpen_Ioo)
    have hq := he q hp hm
    refine ⟨τ ∘ f,V,hV,⟨⟨hm,?_⟩,K.mem,?_⟩,?_,?_⟩
    · rw [mem_preimage,hq.2]
      exact H.mem
    · rw [mem_preimage,K.agrees p hp K.mem]
      exact h
    · exact H.smooth.comp (hf.mono fun _ hy => hy.1.1) fun _ hy => hy.1.2
    · intro z hz hy
      have ht : S.t z ∈ Ioo 0 r := by
        rw [← K.agrees z hz hy.2.1]
        exact hy.2.2
      let w : (S.restrict h₀ hs).M := ⟨z,ht.1.le,(ht.2.trans_le hr).le⟩
      have hw := he w hz hy.1.1
      have hd : f (extChartAt A₄ a z) ∈ D := hy.1.2
      rw [Function.comp_apply]
      refine (congrArg τ hw.2).trans ((H.agrees w hw.1 (hw.2 ▸ hd)).trans ?_)
      exact (S.extend_inc h₀ hs v w).symm
  · refine ScalarRepresentative.of_zero ?_ hp
    have hn : p ∉ tsupport (S.extend h₀ hs v) := fun hx => by
      obtain ⟨q,hq,rfl⟩ := S.extend_support h₀ hs v hx
      exact h (hv.support hq)
    exact notMem_tsupport_iff_eventuallyEq.mp hn

/-- The zero extension of a test of the restriction is a test. -/
theorem Test.extend {r : ℝ} (hr : r ≤ s) {v : (S.restrict h₀ hs).M → ℝ}
    (hv : (S.restrict h₀ hs).Test r v) : S.Test r (S.extend h₀ hs v) := by
  refine ⟨extend_smooth h₀ hs hr hv,?_,?_⟩
  · exact (IsCompact.image hv.compact (S.inc_embedding h₀ hs).continuous).of_isClosed_subset
      (isClosed_tsupport _) (S.extend_support h₀ hs v)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := S.extend_support h₀ hs v hp
    exact hv.support hq

variable (S)

/-- The adjoint coefficients agree. -/
theorem restrict_adj {v : S.M → ℝ} (hv : SmoothScalar A₄ v) (μ : Fin 4) :
    (S.restrict h₀ hs).adj μ (v ∘ S.inc h₀ hs) = S.adj μ v ∘ S.inc h₀ hs := by
  funext p
  have h : (S.restrict h₀ hs).adjCoeff μ p = S.adjCoeff μ (S.inc h₀ hs p) :=
    Finset.sum_congr rfl fun α _ => by rw [S.restrict_conn h₀ hs]
  rw [adj_eq _ (scalar_inc h₀ hs hv),restrict_d h₀ hs hv.mdifferentiable,h]
  exact (S.adj_eq hv μ (S.inc h₀ hs p)).symm

theorem restrict_word (w : List (Fin 4)) : ∀ {v : S.M → ℝ}, SmoothScalar A₄ v →
    (S.restrict h₀ hs).adjWord w (v ∘ S.inc h₀ hs) = S.adjWord w v ∘ S.inc h₀ hs := by
  induction w with
  | nil => exact fun _ => rfl
  | cons μ w ih =>
    intro v hv
    rw [adjWord,S.restrict_adj h₀ hs hv]
    exact ih (S.adj_smooth hv μ)

end Strategy.Slab
end Curvature
