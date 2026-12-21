import Curvature.Initial.LevelData

/-!
# Ambient and intrinsic traces of the regular level forms

If an ambient form vanishes in its last normal slot, raising the first
slot gives a map into the tangent plane. Cyclicity of trace then reduces
the ambient trace to the trace after restriction to the plane.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Atlas Hypersurface
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

variable (s : ℝ)

theorem trace_restrict (x : level U u s) (A : LinearMap.BilinForm ℝ (TangentSpace I x.val))
    (hA : ∀ v, A v (normal g u x.val) = 0) :
    letI := (D.embedded s).charted
    ∀ B : Module.End ℝ (TangentSpace J x),
      (∀ v w, A (D.incl s x v) (D.incl s x w) = D.gamma s x (B v) w) →
      LinearMap.trace ℝ _ ((D.metric.flat x.val).symm.toLinearMap.comp A) =
        LinearMap.trace ℝ _ B := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  letI := tangent_finite I x.val
  letI := tangent_finite J x
  intro B hB
  let F := (D.metric.flat x.val).symm.toLinearMap.comp A
  let L := (D.incl s x).toLinearMap
  have hf (v w) : g x.val (F v) w = A v w := D.metric.sharp_apply _ _
  have hi : Function.Injective L := (D.embedded s).inclusion_injective_deriv x
  obtain ⟨P,hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he (v) : P (L v) = v := DFunLike.congr_fun hP v
  have hr (v) : L (P (F v)) = F v := by
    have H : g x.val (normal g u x.val) (F v) = 0 := by
      rw [D.metric.symm, hf, hA]
    obtain ⟨w, hw⟩ := (D.tangent_normal s x _).mpr H
    change L w = F v at hw
    rw [← hw, he]
  have hb (v) : P (F (L v)) = B v := by
    apply (D.riemannian s).nondegenerate x
    ext w
    change g x.val (L (P (F (L v)))) (L w) = D.gamma s x (B v) w
    rw [hr, hf]
    exact hB v w
  have h₁ : F = L.comp (P.comp F) := LinearMap.ext fun v => (hr v).symm
  have h₂ : (P.comp F).comp L = B := LinearMap.ext hb
  exact (congrArg (LinearMap.trace ℝ _) h₁).trans
    ((LinearMap.trace_comp_comm' (P.comp F) L).trans (congrArg (LinearMap.trace ℝ _) h₂))

theorem mean_eq (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    D.mean x.val = (D.hypersurface s).mean x := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  refine D.trace_restrict s x (D.theta x.val).toBilinForm ?_ ((D.hypersurface s).shape x) ?_
  · intro v
    change D.theta x.val v (normal g u x.val) = 0
    rw [D.theta_apply, D.proj_normal x.property.1, map_zero]
  · intro v w
    have H := (D.hypersurface s).shape_lower x v w
    rw [D.form_eq] at H
    exact H.symm

theorem normSq_eq (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    D.normSq x.val = (D.hypersurface s).normSq x := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  let H := D.hypersurface s
  refine D.trace_restrict s x (D.thetaSq x.val) ?_ ((H.shape x).comp (H.shape x)) ?_
  · intro v
    have h : D.shape x.val (normal g u x.val) = 0 := by
      apply D.metric.nondegenerate x.val
      ext w
      rw [D.shape_lower, D.theta_apply, D.proj_normal x.property.1, map_zero, map_zero]
      rfl
    rw [D.thetaSq_apply, h, map_zero]
  · intro v w
    rw [D.thetaSq_apply, D.shape_incl, D.shape_incl]
    change D.gamma s x (H.shape x v) (H.shape x w) = D.gamma s x (H.shape x (H.shape x v)) w
    rw [(D.riemannian s).symm]
    exact (H.shape_lower x w _).trans ((H.form_symm x _ _).trans (H.shape_lower x _ w).symm)

end Data
end Curvature.Initial.LocalLevels
