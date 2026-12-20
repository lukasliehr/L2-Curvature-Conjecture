import Curvature.Harmonic.Compactness.Finite.Cover
import Curvature.Analysis.RadialCutoff

/-!
# Finite data after Euclidean identification

Final assembly of `sc:harmonic:compactness-theorem`. The current
sequence is fixed. Choose one threshold for the finite collection of
charts and compactness of the radius-eight balls. All later convergence
statements concern this same tail, for every fixed test.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.Compactness

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} {S : Samples hg p r₀ ε A}
    {χ : A → OpenPartialHomeomorph X X} {G : A → FixedChart.MetricField}

theorem finite_data (R : Realization S X) (h0 : R.pX = 0) (hχ : Transition.Charts R χ G)
    (hG : ∀ a, S.MetricLimit a (G a)) (ht : ∀ a b, LimitCutoffs.Transitions S χ a b)
    (he : ε ≤ LimitNotation.ε₁) (hk : ∀ᶠ j in atTop, IsCompact (closedBall (hg j) (p j) 8)) :
    ∃ (B : Type v) (_ : Fintype B), Nonempty (EuclideanData hg p ε 1 (r₀/10) B) := by
  let B : Type v := ↥(S.labels.level 11)
  let a₀ : B := ⟨S.labels.base,S.labels.nested (Nat.zero_le 11) S.labels.first⟩
  let s := r₀/10
  have hs : 0 < s := by unfold s; linarith [S.positive]
  obtain ⟨hψ,hψk,hψs,hψr,hψ₁,_⟩ := radial_cutoff (Or.inr rfl) (0:X) (half_pos hs) (half_lt_self hs)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hk.and (eventually_ge_atTop (S.labels.threshold 11)))
  have ht₀ := (hk k le_rfl).2
  have ha (a : B) : S.labels.start a ≤ k := (S.labels.start_le a.property).trans ht₀
  let C := fun (a : B) (n : ℕ) => smallChart S a (k+n) ((ha a).trans (Nat.le_add_right k n))
  refine ⟨B, inferInstance, ⟨{
    tolerance := ⟨S.tolerance.1,he⟩
    scale := le_rfl
    positive := hs
    base := a₀
    start := k
    ψ := RadialCutoff.η 0 (s/2) s
    smooth := hψ
    compact := hψk
    support := hψs
    range := hψr
    h := fun a => χ a
    source := fun a => hχ.source a
    regular := fun a => (hχ.smooth a).mono (hχ.source a).subset
    inverse := fun a => hχ.inverse a
    χ := C
    target := fun a n => smallChart_target _ _ _ _
    atlas := fun a n => smallChart_atlas _ _ _ _
    center := ?_
    origin := ?_
    comparison := fun a n => smallChart_comparison _ _ _ _
    compact_ball := ?_
    metric := fun a => tail_metric hχ (ha a) (hG a)
    finite := fun a b => .of_forall fun n y _ z _ => lt_top_iff_ne_top.mpr
      ((hg (k+n)).finite_edist _ _)
    distances := fun a b => tail_distances hχ (ha a) (ha b)
    cover := ?_
    limit_cover := ?_
    tests := fun a b O _ hO φ hφ hc hs' => tail_tests hχ (ha a) (ha b) (ht a b) hO hφ hc hs'
  }⟩⟩
  · intro n
    exact (S.symm_zero S.labels.base (k+n) ((ha a₀).trans (Nat.le_add_right _ _))).trans
      (S.base _ _)
  · exact (hχ.agree S.labels.base (mem_ball_self (by linarith [S.positive]))).symm.trans h0
  · intro n
    rw [mul_one]
    exact (hk _ (Nat.le_add_right k n)).1
  · intro n x hx
    rw [mul_one] at hx
    exact sample_sum hψs hψr hψ₁ (k+n) (ht₀.trans (Nat.le_add_right _ _)) x hx
  · intro x hx
    rw [mul_one] at hx
    exact limit_sum h0 hχ hψs hψr hψ₁ x hx

end Curvature.Harmonic.Compactness
