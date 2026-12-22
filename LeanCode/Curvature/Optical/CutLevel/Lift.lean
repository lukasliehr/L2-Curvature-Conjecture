import Curvature.Optical.CutLevel.Basic

/-!
# The spatial tangent plane and the optical screen

A lift is an isometry of the actual tangent space of the embedded
level onto the screen. The normal-plane calculation in
`st:ff098-1:level` then works for both kinds of optical data and for
the time-face representatives in ambient coordinates.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

/-- An isometric identification with the two-dimensional screen. -/
structure Lift (C : CutLevel E M) {c : ℝ} (q : C.level c) (s : Screen V) where
  valid : s.Valid
  dim : finrank ℝ V = 4
  e : C.tangent q ≃ₗ[ℝ] s.plane
  metric : ∀ u v, s.gamma (e u) (e v) = C.γ c q u v

namespace Lift

variable {C : CutLevel E M} {c : ℝ} {q : C.level c} {s : Screen V} (A : C.Lift q s)

def ofMap [FiniteDimensional ℝ V] (hs : s.Valid) (hd : finrank ℝ V = 4)
    (j : C.tangent q →ₗ[ℝ] V) (hj : ∀ v, j v ∈ s.plane)
    (hp : ∀ v w, s.flat (j v) (j w) = C.γ c q v w) : C.Lift q s := by
  letI := (C.embedded c).charted
  letI := (C.embedded c).manifold
  let L := j.codRestrict s.plane hj
  have hi : Function.Injective L := by
    intro v w h
    have hc : j v = j w := congrArg Subtype.val h
    apply (C.riemannian c).nondegenerate q
    apply ContinuousLinearMap.ext
    intro y
    rw [← hp, ← hp, hc]
  have hr : finrank ℝ (C.tangent q) = finrank ℝ s.plane := by
    rw [C.tangent_dim,hs.finrank_plane,hd]
  exact ⟨hs,hd,LinearEquiv.ofInjectiveOfFinrankEq L hi hr,hp⟩

theorem range (w : V) : (∃ x, (A.e x).val = w) ↔ w ∈ s.plane := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (A.e x).property
  · intro hw
    exact ⟨A.e.symm ⟨w,hw⟩,congrArg Subtype.val (A.e.apply_symm_apply _)⟩

include A in
theorem null_pair :
    s.flat (s.T + s.N) (s.T + s.N) = 0 ∧ s.flat (s.T - s.N) (s.T - s.N) = 0 ∧
      s.flat (s.T + s.N) (s.T - s.N) = -2 := by
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
    A.valid.time,A.valid.unit,A.valid.orthogonal,A.valid.orthogonal']
  norm_num

include A in
theorem decomposition (w : V) :
    w = s.proj w - (s.flat w (s.T - s.N) / 2) • (s.T + s.N) -
      (s.flat w (s.T + s.N) / 2) • (s.T - s.N) := by
  rw [A.valid.proj_formula,map_sub,map_add]
  module

theorem normal_iff (w : V) : (∀ x, s.flat w (A.e x).val = 0) ↔
    w ∈ Submodule.span ℝ ({s.T + s.N,s.T - s.N} : Set V) := by
  rw [Submodule.mem_span_pair]
  constructor
  · intro h
    have hp : s.proj w = 0 := by
      let v : s.plane := ⟨s.proj w,A.valid.proj_mem w⟩
      have hv : v = 0 := by
        by_contra hn
        have h₀ := h (A.e.symm v)
        rw [A.e.apply_symm_apply] at h₀
        exact (A.valid.positive v hn).ne' ((s.proj_pair w v).trans h₀)
      exact congrArg Subtype.val hv
    refine ⟨-(s.flat w (s.T - s.N) / 2),-(s.flat w (s.T + s.N) / 2),?_⟩
    have ht := A.decomposition w
    rw [hp,zero_sub] at ht
    rw [neg_smul,neg_smul,← sub_eq_add_neg,← ht]
  · rintro ⟨a,b,rfl⟩ x
    obtain ⟨ht,hn⟩ := s.mem.mp (A.e x).property
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,ht,hn,sub_zero,add_zero,smul_zero]

end Lift
end Curvature.Optical.CutLevel
