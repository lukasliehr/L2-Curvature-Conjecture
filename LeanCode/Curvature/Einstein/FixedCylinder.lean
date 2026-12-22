import Curvature.Einstein.FixedCylinder.Cutoff
import Curvature.Einstein.FixedCylinder.Germs
import Curvature.Einstein.FixedCylinder.Geometry

/-!
# Small canonical developments on a fixed cylinder

Lemma 27.60 (`st:a16-harmonic-overlap:model`). Only the order-three
spatial bound and ellipticity enter the time choice. A single smooth
metric on one open set has the prescribed bottom jets, satisfies the
vacuum and coordinate wave equations, and obeys every Cartesian bound.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.FixedCylinder

open CanonicalSlab (initialMetric)
open CanonicalData (g₀ g₁)
open Iteration (Domain metricField)

variable {Λ A₃ : ℝ}

theorem localization (hΛ : 1 ≤ Λ) :
    ∃ L : ℕ → ℝ, (∀ p, 0 ≤ L p) ∧ ∀ (A : ℕ → ℝ), (∀ m, 0 ≤ A m) →
    ∀ a : ℝ, 0 ≤ a → ∀ h k : ConstraintFields.Field, Data Λ a A h k →
    ∃ h' k' : ConstraintFields.Field, Localized Λ a (inputCost L A) h' k' ∧
      EqOn (g₀ h') (g₀ h) (ball (0:Domain) (7/4)) ∧
      EqOn (g₁ h' k') (g₁ h k) (ball (0:Domain) (7/4)) ∧
      ∀ x ∈ ball (0:Domain) (5/4), ‖initialMetric h' x - entryEquiv 4 eta‖ ≤ A 0 * a := by
  obtain ⟨χ,hχ,hs,hr,he⟩ := fixed_cutoff
  obtain ⟨L,hL,H⟩ := cutoff_estimate hχ hs
  refine ⟨L,hL,fun A hA a ha h k d => ?_⟩
  let h' := fun x => 1 + χ x • (h x - 1)
  let k' := fun x => χ x • k x
  obtain ⟨hp,hb,hd,hv,e₀,e₁⟩ := localize hΛ hχ hs hr
    (fun x hx => he x (ball_subset_closedBall hx)) d.patch d.bounds d.vacuum
  have est (p : ℕ) := H p _ (mul_nonneg (hA (p+1)) ha) h k d.patch (d.control ha hA (p+1))
  refine ⟨h',k',⟨hp,hb,hd,hv,fun p => (est p).1,fun p => (est p).2.1,fun p => ?_⟩,
    e₀,e₁,fun x hx => ?_⟩
  · rw [inputCost,mul_assoc]
    exact (est p).2.2
  · have eq : h' x = h x := by
      unfold h'
      rw [he x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx)),
        one_smul,add_comm,sub_add_cancel]
    change ‖entryEquiv 4 (g₀ h' x) - entryEquiv 4 eta‖ ≤ _
    rw [CanonicalSlab.entry_norm (h := h') hp,eq]
    exact d.base ha hA (ball_subset_ball (by norm_num) hx)

/-- Choose the interval and a rule for all constants before the higher
data, the amplitude and the fields. The equality clause fixes exactly
which entries of the sequence the rule may use. -/
theorem model (hΛ : 1 ≤ Λ) (h₃ : 0 ≤ A₃) :
    ∃ (τ : ℝ) (M : (ℕ → ℝ) → ℕ → ℝ), 0 < τ ∧
      (∀ A m, 0 < M A m) ∧
      (∀ A A' m, (∀ n ≤ max 3 (m+2), A n = A' n) → M A m = M A' m) ∧
      ∀ A : ℕ → ℝ, (∀ m, 0 ≤ A m) → A 3 = A₃ →
      ∀ a ∈ Icc (0:ℝ) 1, ∀ h k : ConstraintFields.Field, Data Λ a A h k →
        ∃ (V : Set X) (g : X → Sym 4), Development τ a (M A) h k V g := by
  obtain ⟨L,hL,H⟩ := localization hΛ
  let B₂ := L 2 * A₃
  obtain ⟨T,R,D,C,ht,_,_,_,_,E⟩ := evolution hΛ (mul_nonneg (hL 2) h₃)
  let τ := duration T (Filled.cW hΛ)
  refine ⟨τ,cost τ B₂ D L C,(duration_mem ht (Filled.cW_pos hΛ)).1,
    cost_pos _ _ _ _ _,fun _ _ _ he => cost_congr _ _ _ _ _ he,?_⟩
  intro A hA h₂ a ha h k d
  obtain ⟨h',k',p,e₀,e₁,hx⟩ := H A hA a ha.1 h k d
  have he : inputCost L A 2 = B₂ := congrArg (L 2 * ·) h₂
  obtain ⟨G,U,s,hd,hv,hb⟩ := E a ha _ he h' k' p
  exact ⟨region T (Filled.cW hΛ),metricField G,transfer hΛ ht ha.1 p.patch s hd e₀ e₁ hv hb hx⟩

end Curvature.Einstein.FixedCylinder
