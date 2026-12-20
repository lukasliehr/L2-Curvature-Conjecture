import Curvature.Hilbert.Implicit.Regularity
import Curvature.Hilbert.Implicit.Graph

/-!
# Uniform implicit function on a fixed ball

Theorem 6.16 (`st:hilbert-a:implicit-ball`). All finite estimates use the
same solution. The sequence of constants is fixed by the given data
through the recurrence in `ImplicitBall.constant_eq`.
-/

open Filter Metric Set
open scoped ContDiff Topology NNReal

noncomputable section

namespace Curvature.Hilbert

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

namespace ImplicitBall

variable {F : Domain X Y → Z} {L : Y ≃L[ℝ] Z} {P : Set X} {c : Y} {R q : ℝ}
    {k : ℕ∞ω} {M : ℕ → ℝ} {x : X} {s : X → Y}

theorem Bounds.all_orders (h : Bounds F L P c R q k M)
    (hs : ∀ t ∈ P, s t ∈ closedBall c R ∧ F (pair t (s t)) = 0)
    (hx : x ∈ P) (n : ℕ) (hn : 1 ≤ n) (hnk : (n : ℕ∞ω) ≤ k) :
    ‖iteratedFDeriv ℝ n s x‖ ≤ constant (K L q) M n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n = 1
    · subst n
      rw [norm_iteratedFDeriv_one, constant_one]
      exact h.first_bound hs hx
    have hz : F ∘ graph s =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h.openP.mem_nhds hx] with t ht using (hs t ht).2
    have hi := h.partial_inverse hx (hs x hx).1
    have hm (j : ℕ) (hj : j ≤ n) : (j : ℕ∞ω) ≤ k := le_trans (by exact_mod_cast hj) hnk
    exact higher_bound (by omega) ((h.regularity hs hx).1.of_le hnk)
      ((h.smooth x hx (s x) (hs x hx).1).of_le hnk) hz h.K_nonneg hi.1 hi.2
      (fun i hi hin => h.bound i hi (hm _ hin) x hx _ (hs _ hx).1)
      (fun j hj hjn => ih j hjn hj (hm _ hjn.le))

theorem Bounds.solve (h : Bounds F L P c R q k M) :
    ∃ s : X → Y,
      (∀ x ∈ P, s x ∈ closedBall c R ∧ F (pair x (s x)) = 0 ∧
        ∀ y ∈ closedBall c R, F (pair x y) = 0 → y = s x) ∧
      (∀ x ∈ P, ∀ t ∈ P, ‖s x - s t‖ ≤ K L q * M 1 * ‖x - t‖) ∧
      ContDiffOn ℝ k s P ∧
      (∀ x ∈ P, (Dy F x (s x)).IsInvertible ∧ ‖(Dy F x (s x)).inverse‖ ≤ K L q ∧
        fderiv ℝ s x = -((Dy F x (s x)).inverse.comp (Dx F x (s x)))) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℕ∞ω) ≤ k → ∀ x ∈ P,
        ‖iteratedFDeriv ℝ n s x‖ ≤ constant (K L q) M n := by
  classical
  have he (x : X) : ∃ y, x ∈ P → y ∈ closedBall c R ∧ F (pair x y) = 0 := by
    by_cases hx : x ∈ P
    · obtain ⟨y, hy⟩ := (h.unique_root hx).exists
      exact ⟨y, fun _ => hy⟩
    exact ⟨c, fun hp => (hx hp).elim⟩
  choose s hs using he
  refine ⟨s, fun x hx => ⟨(hs x hx).1, (hs x hx).2,
    fun y hy hz => (h.unique_root hx).unique ⟨hy, hz⟩ (hs x hx)⟩,
    fun x hx t ht => h.stability hx ht (hs x hx).1 (hs t ht).1 (hs x hx).2 (hs t ht).2,
    fun x hx => (h.regularity hs hx).1.contDiffWithinAt, fun x hx => ?_,
    fun n hn hnk _ hx => h.all_orders hs hx n hn hnk⟩
  obtain ⟨hi, hb⟩ := h.partial_inverse hx (hs x hx).1
  exact ⟨hi, hb, (h.regularity hs hx).2⟩

end ImplicitBall

open ImplicitBall

/-- An open parameter ball, a closed solution ball, and a single pair of
inverse linear maps. Values of the equation away from the open set are
irrelevant, including for the derivatives on the boundary of the ball. -/
theorem implicit_ball (p : X) (r : ℝ) (c : Y) {R q : ℝ} (hR : 0 < R)
    (hq : 0 ≤ q) (hq' : q < 1) {O : Set (Domain X Y)} (ho : IsOpen O)
    (hbox : ∀ x ∈ ball p r, ∀ y ∈ closedBall c R, pair x y ∈ O)
    {k : ℕ∞ω} (hk : 1 ≤ k) {F : Domain X Y → Z} (hf : ContDiffOn ℝ k F O)
    (L : Y →L[ℝ] Z) (Q : Z →L[ℝ] Y) (hl : Function.LeftInverse Q L)
    (hr : Function.RightInverse Q L) (M : ℕ → ℝ)
    (hm : ∀ j : ℕ, 1 ≤ j → (j : ℕ∞ω) ≤ k → ∀ x ∈ ball p r, ∀ y ∈ closedBall c R,
      ‖iteratedFDeriv ℝ j F (pair x y)‖ ≤ M j)
    (hnear : ∀ x ∈ ball p r, ∀ y ∈ closedBall c R,
      ‖ContinuousLinearMap.id ℝ Y - Q.comp (Dy F x y)‖ ≤ q)
    (hcentre : ∀ x ∈ ball p r, ‖Q (F (pair x c))‖ ≤ (1 - q) * R) :
    let K := ‖Q‖ / (1 - q)
    ∃ s : X → Y,
      (∀ x ∈ ball p r, s x ∈ closedBall c R ∧ F (pair x (s x)) = 0 ∧
        ∀ y ∈ closedBall c R, F (pair x y) = 0 → y = s x) ∧
      (∀ x ∈ ball p r, ∀ t ∈ ball p r, ‖s x - s t‖ ≤ K * M 1 * ‖x - t‖) ∧
      ContDiffOn ℝ k s (ball p r) ∧
      (∀ x ∈ ball p r, (Dy F x (s x)).IsInvertible ∧ ‖(Dy F x (s x)).inverse‖ ≤ K ∧
        fderiv ℝ s x = -((Dy F x (s x)).inverse.comp (Dx F x (s x)))) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℕ∞ω) ≤ k → ∀ x ∈ ball p r,
        ‖iteratedFDeriv ℝ n s x‖ ≤ constant K M n := by
  let e := ContinuousLinearEquiv.equivOfInverse L Q hl hr
  have h : Bounds F e (ball p r) c R q k M := ⟨isOpen_ball, convex_ball p r, hR, hq,
    hq', hk, fun x hx y hy => hf.contDiffAt (ho.mem_nhds (hbox x hx y hy)), hm, hnear, hcentre⟩
  exact h.solve

end Curvature.Hilbert
