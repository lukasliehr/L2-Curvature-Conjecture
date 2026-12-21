import Curvature.Initial.ForcedStrip.Leaf.Contraction.Duality
import Curvature.Initial.ForcedStrip.Norms.Tests

/-!
# Uniqueness from compact horizontal tests

For `st:initial-angular:setting`, the negative-order extensions
are genuinely fixed by their formula on compactly supported smooth
arguments. Work in a product of the horizontal class topologies.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Initial.ForcedStrip.Leaf
open Parabolic.Graph (Plane)
open Sobolev (Hs)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz L1Loc)
open Norms (Horizontal)

variable {ι : Type*} [Fintype ι] {b c : ℝ}

def Core (ι : Type*) (b : ℝ) : Set (Row ι b) :=
  {u | ∃ f : ι → Plane → ℂ, Charts f u ∧ ∀ i, HasCompactSupport (f i)}

theorem dense_core (ι : Type*) (b : ℝ) : Dense (Core ι b) := by
  let S : Set (Horizontal b) := (Hs.ofSchwartz b) '' {φ : 𝓢(Plane, ℂ) | HasCompactSupport φ}
  have hd : Dense S := Hs.dense_compact_physical b 2
  refine (dense_pi (s := fun _ : ι => S) univ (fun _ _ => hd)).mono ?_
  intro u hu
  choose f hf he using (show ∀ i : ι, ∃ f : 𝓢(Plane, ℂ),
    HasCompactSupport f ∧ Hs.ofSchwartz b f = u i from fun i => hu i (mem_univ _))
  refine ⟨fun i => (f i : Plane → ℂ),⟨fun i => (f i).smooth ⊤,fun i => ?_⟩,hf⟩
  rw [← he i]
  refine ⟨(f i).continuous.locallyIntegrable,?_⟩
  apply Subtype.ext
  funext φ
  rw [complexInjection_apply,Hs.action_ofSchwartz,L1Loc.injection_ofFunction]
  rfl

theorem Acts.test {a : ι → Plane → ℂ} {u : Row ι b} {v : Horizontal c}
    (h : Acts a u v) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (φ : CompactTest) :
    (complexInjection c v).val φ =
      ∑ i, (complexInjection b (u i)).val (Norms.testProduct _ (ha i) φ) := by
  obtain ⟨ψ,hψ,hv⟩ := h φ
  rw [hv]
  refine Finset.sum_congr rfl fun i _ => congrArg (complexInjection b (u i)).val ?_
  ext y
  rw [hψ,Norms.testProduct_apply,mul_comm]

end Curvature.Initial.ForcedStrip.Leaf
