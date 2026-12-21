import Curvature.Einstein.State.Uniform
import Curvature.Einstein.CanonicalSlab.Constraints
import Curvature.Einstein.CanonicalSlab.Propagation

/-!
# Canonical two-sided evolution with a constrained base

Lemma 27.50. Choose all constants before either field, and choose one
solution before the open constraint set. Every such set gives vacuum
and the four harmonic coordinate equations in its strict region of
dependence. The extended distance convention includes the whole base.

See `st:fm029-7:canonical-slab`.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.CanonicalSlab
open CanonicalData (g₀ g₁)
open Reduction (E State decode)
open Iteration (Domain AllOrders initialState metricField openSlab Uniform size)

def initialMetric (h : ConstraintFields.Field) : Domain → E :=
  fun x => entryEquiv 4 (g₀ h x)

def initialVelocity (h k : ConstraintFields.Field) : Domain → E :=
  fun x => entryEquiv 4 (g₁ h k x)

def initial (h k : ConstraintFields.Field) :=
  initialState (initialMetric h) (initialVelocity h k)

theorem pull_initial (h k : ConstraintFields.Field) :
    decode ∘ initialMetric h = g₀ h ∧ decode ∘ initialVelocity h k = g₁ h k :=
  ⟨funext fun _ => (entryEquiv 4).symm_apply_apply _,
    funext fun _ => (entryEquiv 4).symm_apply_apply _⟩

open scoped Matrix.Norms.Frobenius in
def Decay (h : ConstraintFields.Field) : Prop := MemLp (h - fun _ => 1) 6 volume

theorem canonical_slab {Λ I₂ : ℝ} (hΛ : 1 ≤ Λ) (hI : 0 ≤ I₂) :
    ∃ (T R : ℝ) (C : ℕ → ℕ → ℝ), 0 < T ∧ T ≤ 1 ∧ 1 ≤ R ∧ (∀ j m, 0 < C j m) ∧
    ∀ h k : ConstraintFields.Field, ConstraintFields.Patch univ h k →
      (∀ x, ∀ v : SpatialVector,
        Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (h x) *ᵥ v.ofLp ∧
        v.ofLp ⬝ᵥ (h x) *ᵥ v.ofLp ≤ Λ * ‖v‖^2) →
      Decay h → AllOrders (initial h k) → size 2 (initial h k) ≤ I₂ →
      ∃ (G : Iteration.Field E) (U : Iteration.Field State),
        Uniform Λ T R C (initialMetric h) (initialVelocity h k) G U ∧
        HasData (openSlab T) (metricField G) (g₀ h) (g₁ h k) ∧
        ∀ O : Set Domain, IsOpen O → ConstraintFields.Vacuum O h k →
          ∀ x ∈ strictRegion T (Filled.cW hΛ) O,
            Chart.ricci (metric (metricField G)) x = 0 ∧
            ∀ i, scalarWave (metricField G) (coordinate i) x = 0 := by
  obtain ⟨T,R,C,ht,hcap,hr,hc,H⟩ := Iteration.uniform_iteration hΛ hI
  refine ⟨T,R,C,ht,hcap,hr,hc,?_⟩
  intro h k p hb h₆ hm h₂
  have hd := pull_initial h k
  obtain ⟨G,U,s⟩ := H (initialMetric h) (initialVelocity h k)
    ((entryEquiv 4).contDiff.comp (data_smooth p).1)
    ((entryEquiv 4).contDiff.comp (data_smooth p).2)
    (fun x => by rw [← Function.comp_apply (f := decode),hd.1]; exact data_values p hb x)
    (data_six p h₆) hm h₂
  have hi := s.data
  rw [hd.1,hd.2] at hi
  refine ⟨G,U,s,hi,fun O ho hv => ?_⟩
  obtain ⟨h₀,h₁⟩ := initial_gauge ht p s.solves hi ho hv
  exact propagation hΛ s.solves.smooth s.values s.reduced h₀ h₁

end Curvature.Einstein.CanonicalSlab
