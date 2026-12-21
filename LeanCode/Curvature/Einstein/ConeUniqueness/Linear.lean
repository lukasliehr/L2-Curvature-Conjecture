import Curvature.Einstein.ConeUniqueness.System

/-!
# Uniqueness for a linear wave with zeroth and first order terms

For `st:a3-end-wave:cones`, finite propagation applies on the open
spatial sections of the reflected cone. The base values also determine
the spatial derivatives there. Continuity then includes the closed
sections, with the same argument for a cone of zero height.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

namespace Data

variable (K : Data) {q : ℕ} {D : Set X} {g : X → Sym 4} {B : X → Lower q}
    {u : X → Eucl q}

/-- Spatial differentiation of zero values on the open base. -/
theorem spatial_zero (hT : 0 < K.height) (hs : K.closed ⊆ D) (hf : ContDiffOn ℝ ∞ u D)
    (h₀ : ∀ y ∈ ball K.center K.radius, u (point 0 y) = 0)
    {y : Eucl 3} (hy : y ∈ ball K.center K.radius) (j : Fin 3) :
    dₐ D u j.succ (point 0 y) = 0 := by
  have hp : (0,y) ∈ K.forward := by
    rw [forward,Wave.mem_cone_iff,mul_zero,sub_zero]
    exact ⟨⟨le_rfl,K.time⟩,hy⟩
  have he : (fun r : ℝ => (u ∘ K.reflect) (0,y + r • axis j)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : Continuous (fun r : ℝ => y + r • axis j) := by fun_prop
    have hm : y + (0:ℝ) • axis j ∈ ball K.center K.radius := by simpa using hy
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hm)] with r hr
    rw [Function.comp_apply,K.reflect_zero]
    exact h₀ _ hr
  have hd := K.space_derivative hT hs hf j hp
  rw [K.reflect_zero] at hd
  rw [← hd]
  exact he.deriv_eq.trans (deriv_const _ _)

theorem initial_state (hT : 0 < K.height) (hs : K.closed ⊆ D) (hf : ContDiffOn ℝ ∞ u D)
    (h₀ : ∀ y ∈ ball K.center K.radius, u (point 0 y) = 0)
    (h₁ : ∀ y ∈ ball K.center K.radius, dₐ D u 0 (point 0 y) = 0)
    {y : Eucl 3} (hy : y ∈ ball K.center K.radius) :
    (state D u ∘ K.reflect) (0,y) = 0 := by
  have he : inputs D u (point 0 y) = 0 := by
    refine Prod.ext (h₀ _ hy) ?_
    funext j
    cases j using Fin.cases with
    | zero => exact h₁ _ hy
    | succ i => exact K.spatial_zero hT hs hf h₀ hy i
  rw [Function.comp_apply,K.reflect_zero,state,he,map_zero]

theorem closed_of_forward (hs : K.closed ⊆ D) (hf : ContinuousOn u D)
    (he : ∀ p ∈ K.forward, (u ∘ K.reflect) p = 0) : ∀ x ∈ K.closed, u x = 0 := by
  intro x hx
  let p := (K.sign * x 0,spacePart x)
  have heq : K.reflect p = x := K.reflect_involutive x
  have hp' : p ∈ K.forwardClosed := (K.reflect_closed p).mp (heq.symm ▸ hx)
  have hh : ContinuousOn (u ∘ K.reflect) K.forwardClosed :=
    hf.comp K.reflect.continuous.continuousOn (fun _ hz => hs (K.reflect_maps hz))
  have hz := Wave.zero_limit_on_cone K.radius_pos he hp'
    ((hh _ hp').mono K.forward_subset)
  rwa [Function.comp_apply,heq] at hz

/-- Linear cone theorem. The coefficients of the lower terms only
need to be continuous. The speed and positivity tests concern the
principal metric on the cone alone. -/
theorem linear_vanishes (hs : K.closed ⊆ D) (hu : UniqueDiffOn ℝ D)
    (hc : D ⊆ closure (interior D)) (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular)
    (ha : MapsTo g K.closed admissible) (hv : K.Speed g)
    (hf : ContDiffOn ℝ ∞ u D) (hB : ContinuousOn B D)
    (he : ∀ x ∈ D, waveOp D g u x = B x (inputs D u x))
    (h₀ : ∀ y ∈ ball K.center K.radius, u (point 0 y) = 0)
    (h₁ : ∀ y ∈ ball K.center K.radius, dₐ D u 0 (point 0 y) = 0) :
    ∀ x ∈ K.closed, u x = 0 := by
  apply K.closed_of_forward hs hf.continuousOn
  rcases K.time.eq_or_lt with hT|hT
  · rintro ⟨s,y⟩ hp
    rw [forward,Wave.mem_cone_iff,← hT,Icc_self,mem_singleton_iff] at hp
    obtain ⟨rfl,hy⟩ := hp
    rw [Function.comp_apply,K.reflect_zero]
    exact h₀ y (by simpa using hy)
  have hS := K.system_regular hT hs hg hd hB
  have H := Wave.cone_vanishes_relative hS K.speed_pos.le
    (fun _ hp => K.system_positive B ha hp) (fun _ hp => K.system_speed B ha hv hp)
    continuousOn_const (K.reflected_regular hT hs (state_smooth hu hf))
    (K.system_solves hT hs hu hc hf he) (fun _ _ => rfl)
    (fun _ hy => K.initial_state hT hs hf h₀ h₁ hy)
  intro p hp
  have hh := congrArg (read q) (H p hp)
  rw [Function.comp_apply,state,read_store,map_zero] at hh
  exact congrArg Prod.fst hh

end Data
end Curvature.Einstein.Cone
