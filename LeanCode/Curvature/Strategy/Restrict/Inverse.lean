import Curvature.Strategy.Inverse
import Curvature.Strategy.Restrict.Leaf
import Curvature.Green.Weak.Isometry

/-!
# The leafwise inverse on the restriction

For `st:strategyoftheproof:setting`. The weak solution class of the inverse Laplacian and
its uniqueness are invariant under isometries. Hence the potential of the restriction is
the restricted potential.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy

open Harmonic (X volumeMeasure)
open Green (pullCovector)

local notation "S₃" => 𝓘(ℝ,X)
local notation "A₄" => 𝓡∂ 4

section Leaf

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    [TopologicalSpace N'] [ChartedSpace X N'] [IsManifold 𝓘(ℝ,X) ∞ N']
    [T2Space N'] [SecondCountableTopology N'] [MeasurableSpace N'] [BorelSpace N']
    (e : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) N N' ∞)
    {g : BilinearField 𝓘(ℝ,X) N} {h : BilinearField 𝓘(ℝ,X) N'}
    (hg : IsRiemannian 𝓘(ℝ,X) g) (hh : IsRiemannian 𝓘(ℝ,X) h)
    (he : inducedField S₃ S₃ e h = g) {F : (N' → ℝ) → ℝ} {F' : (N → ℝ) → ℝ}
    (hF : ∀ v, F' (v ∘ e) = F v)
include he hF

omit [T2Space N] [T2Space N'] in
theorem WeakPoisson.pull {u : N' → ℝ} (hu : WeakPoisson hh F u) :
    WeakPoisson hg F' (u ∘ e) := by
  have hm := Green.pull_volume e hg hh he
  obtain ⟨q,hq,hq',H⟩ := hu.equation
  refine ⟨hu.six.comp_measurePreserving hm,pullCovector e q,hq.pull e hg hh he,?_,fun v hv => ?_⟩
  · rw [show Green.covectorLength g (pullCovector e q) = Green.covectorLength h q ∘ e from
      funext (Green.pull_length e hg hh he q)]
    exact hq'.comp_measurePreserving hm
  · have hs : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ v := contMDiffOn_univ.mp hv.1
    have hs' : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (v ∘ e.symm) := hs.comp e.symm.contMDiff
    have hc : HasCompactSupport v := hv.2.comp_homeomorph (Homeomorph.Set.univ N).symm
    have hv' : Green.Test univ ∞ (v ∘ e.symm) :=
      ⟨contMDiffOn_univ.mpr hs',(hc.comp_homeomorph e.symm.toHomeomorph).comp_homeomorph
        (Homeomorph.Set.univ N')⟩
    have hv₀ : (v ∘ e.symm) ∘ e = v := funext fun x => congrArg v (e.symm_apply_apply x)
    have hd (x : N) : mvfderiv S₃ v x = pullCovector e (mvfderiv S₃ (v ∘ e.symm)) x := by
      rw [← Green.pull_differential e (hs'.mdifferentiable (by simp)) x,hv₀]
    have h₁ := H _ hv'
    rw [← hF,hv₀,← hm.integral_comp e.toHomeomorph.measurableEmbedding] at h₁
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h₁
    rw [← Green.pull_pair e hg hh he]
    exact congrArg (fun ℓ => pullCovector e q x ((g x).inverse ℓ)) (hd x)

omit [T2Space N] [T2Space N'] in
/-- The leafwise inverse is natural under isometries. -/
theorem IsInverse.pull {u : N' → ℝ} (hu : IsInverse hh F u) : IsInverse hg F' (u ∘ e) := by
  have hm := Green.pull_volume e hg hh he
  refine ⟨hu.solution.pull e hg hh he hF,fun w hw => ?_⟩
  have hs : inducedField S₃ S₃ e.symm g = h := IsometricPullback.symm e he
  have hw' := hw.pull e.symm hh hg hs (F' := F) fun v => by
    rw [← hF]
    exact congrArg F' (funext fun x => congrArg v (e.symm_apply_apply x))
  have h := hm.quasiMeasurePreserving.ae_eq_comp (hu.unique _ hw')
  have h₀ : w =ᵐ[volumeMeasure hg] (w ∘ e.symm) ∘ e :=
    Eventually.of_forall fun x => congrArg w (e.symm_apply_apply x).symm
  exact h₀.trans h

end Leaf

namespace Slab

universe u
variable (S : Slab.{u}) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- The independent connection entries restrict. -/
theorem restrict_A (a : Fin 3 × Pair) : (S.restrict h₀ hs).A a = S.A a ∘ S.inc h₀ hs :=
  funext fun p => S.restrict_conn h₀ hs _ _ _ p

theorem restrict_A₀ (a : Pair) : (S.restrict h₀ hs).A₀ a = S.A₀ a ∘ S.inc h₀ hs :=
  funext fun p => S.restrict_conn h₀ hs _ _ _ p

theorem restrict_curlA (a : Fin 3 × Pair) :
    (S.restrict h₀ hs).curlA a = S.curlA a ∘ S.inc h₀ hs := by
  funext p
  change (∑ j : Fin 3, ∑ l : Fin 3, WeylArray.epsilon a.1 j l *
    (S.restrict h₀ hs).d j.succ ((S.restrict h₀ hs).A (l,a.2)) p) =
      ∑ j : Fin 3, ∑ l : Fin 3, WeylArray.epsilon a.1 j l * S.d j.succ (S.A (l,a.2)) (S.inc h₀ hs p)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [S.restrict_A h₀ hs]
  exact congrArg (WeylArray.epsilon a.1 j l * ·)
    (restrict_d h₀ hs (S.conn_smooth _ _ _).mdifferentiable _ p)

variable {S}

/-- The potential restricts. -/
theorem IsPotential.restrict {I : Set ℝ} {B : Fin 3 × Pair → S.M → ℝ} (hB : S.IsPotential I B) :
    (S.restrict h₀ hs).IsPotential I fun a => B a ∘ S.inc h₀ hs := by
  intro r hr a
  refine (hB (S.instant h₀ hs r) hr a).pull (S.leaf h₀ hs r) ((S.restrict h₀ hs).riemannian r)
    (S.riemannian (S.instant h₀ hs r)) (S.leaf_metric h₀ hs r) fun v => ?_
  have h := (S.leaf_volume h₀ hs r).integral_comp
    (S.leaf h₀ hs r).toHomeomorph.measurableEmbedding fun z => S.curlA a z.val * v z
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  rw [S.restrict_curlA h₀ hs]
  rfl

end Slab
end Curvature.Strategy
