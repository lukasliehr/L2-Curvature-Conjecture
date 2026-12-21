import Curvature.Initial.Structure.NormalLapse.Norm
import Curvature.Initial.Structure.NormalLapse.Source
import Curvature.Initial.Structure.NormalLapse.Residual
import Curvature.Initial.Structure.NormalLapse.Divergence

/-!
# Equation for the normal derivative of the lapse

Lemma 53.7 (`st:PI-regx:Na-equation`).
The identity uses the phase relation on the given open set.\nThe pointwise size bound for the scalar source remains separate.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    (k : BilinearField 𝓘(ℝ,V) M)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
local notation "N" => normal g u
local notation "a" => lapse g u
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem normal_lapse_source
    (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hs : ∀ r ∈ U, ∀ v w, k r v w = k r w v)
    (he : ∀ r ∈ U, D.mean r - normalPart g k u r = 1 - a r)
    (hp : p ∈ U) :
    normalAction g u (fun r => (a r)⁻¹ * D.levelLaplace a r) p =
      normalAction g u (q g u) p - (2 * D.thetaNormalPair p +
      normalAction g u (fun r => D.combined k r (N r) (N r)) p +
      2 * normalAction g u (fun r => k r (D.alpha r) (N r)) p) := by
  let T := fun r => D.combined k r (N r) (N r)
  let K := fun r => k r (D.alpha r) (N r)
  have ht := ((D.smooth_combined_NN k hk).contMDiffAt
    (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hu := ((D.smooth_k_alpha_N k hk).contMDiffAt
    (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hq := (D.smooth_q.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hn := (D.normSq_smooth.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have h : (fun r => (a r)⁻¹ * D.levelLaplace a r) =ᶠ[𝓝 p]
      (q g u - (D.normSq + T + (K + K))) := by
    filter_upwards [D.open_set.eventually_mem hp] with r hr
    simp only [Pi.sub_apply,Pi.add_apply,T,K]
    linarith only [D.source_lapse k hk hs he hr]
  have hd : mvfderiv I (fun r => (a r)⁻¹ * D.levelLaplace a r) p =
      mvfderiv I (q g u - (D.normSq + T + (K + K))) p := h.mfderiv_eq
  rw [← D.normal_normSq hp]
  unfold normalAction act
  dsimp only [T,K] at hd
  rw [hd,mvfderiv_sub hq ((hn.add ht).add (hu.add hu)),mvfderiv_add (hn.add ht) (hu.add hu),
    mvfderiv_add hn ht,mvfderiv_add hu hu,sub_apply,add_apply,add_apply,add_apply,two_mul]

/-- The equation on the true leaf through the point. -/
theorem normal_lapse_equation
    (hk : Tensor.RegularOn (finBasis ℝ V) ∞ (Tensor.ofFormField k) U)
    (hs : ∀ r ∈ U, ∀ v w, k r v w = k r w v)
    (he : ∀ r ∈ U, D.mean r - normalPart g k u r = 1 - a r)
    (s : ℝ) (x : level U u s) :
    D.phaseOperator s (q g u) x = D.divForm s (D.H k s) x + D.h₁ k x.val + D.FD k x.val := by
  letI := (D.embedded s).charted
  rw [phaseOperator,h₁,D.commutator_eq s x,D.normal_lapse_source k hk hs he x.property.1,
    D.source_normal_identity k s N hk D.smooth_normal x,
    D.constraint_source k hk x.property.1,D.div_H]
  ring

end Curvature.Initial.LocalLevels.Data
