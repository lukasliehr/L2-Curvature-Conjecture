import Curvature.Introduction.Propagation.Local.Heights

/-!
# Integral bound on a finite truncation of the end

Lemma 1.27 (`st:fe001-1:local`), Steps 3–4. A single whole-space
graph test bounds the sum for each colour. The class cardinal is
independent of the truncation radius. Applying the estimate to a
directed exhaustion does not move the underlying measure.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Propagation
open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
local notation "L" => 𝓡∂ 4
local notation "E₄" => 𝓡 4

variable {a d ε D : ℝ} {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {f : Y → ℝ≥0∞} {C B : ℝ≥0∞}

theorem finite_cover (V : Lattice → Set Y) (F : Finset Lattice) :
    (∫⁻ y in ⋃ m ∈ F, V m, f y ∂μ) ≤ ∑ m ∈ F, ∫⁻ y in V m, f y ∂μ := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
    exact (lintegral_union_le f _ _).trans (add_le_add le_rfl ih)

theorem graph_sum (hD : ∀ x, ‖fderiv ℝ bump x‖ ≤ D) (he : 0 < ε)
    (hea : ε ≤ a/2) (hed : (1+D)*ε ≤ d)
    (F : Finset Lattice) (Q : ℝ → X → ℝ≥0∞)
    (hw : ∀ g : X → ℝ, ContDiff ℝ 1 g → (∀ x, g x ∈ Icc (-a/2) (a/2)) →
      (∀ x, ‖fderiv ℝ g x‖ ≤ d) → (∫⁻ x, Q (g x) x) ≤ B)
    (V : Lattice → Set Y)
    (hv : ∀ m ∈ F, ∃ u : X → ℝ, Height ε u ∧
      (∫⁻ y in V m, f y ∂μ) ≤ C * ∫⁻ x in ball (center m) 2, Q (u (x-center m)) x) :
    (∑ m ∈ F, ∫⁻ y in V m, f y ∂μ) ≤ 8^3 * (C*B) := by
  classical
  choose! u hu hi using hv
  rw [← Finset.sum_fiberwise F color]
  have hh (c : Color) : (∑ m ∈ F with color m = c, ∫⁻ y in V m, f y ∂μ) ≤ C * B := by
    let A := F.filter fun m => color m = c
    have hc : ∀ i ∈ A, ∀ j ∈ A, color i = color j := fun _ h _ h' =>
      (Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp h').2.symm
    obtain ⟨g,hg,h₁,h₂,heq⟩ := join_heights hD he hea hed A hc u
      (fun i h => hu i (Finset.mem_filter.mp h).1)
    have hd : Set.PairwiseDisjoint (A : Set Lattice) (fun m => ball (center m) 2) := by
      intro i hi j hj hne
      exact (disjoint_balls (hc i hi j hj) hne).mono
        (ball_subset_ball (by norm_num)) (ball_subset_ball (by norm_num))
    have hi' (i) (h : i ∈ A) :
        (∫⁻ y in V i, f y ∂μ) ≤ C * ∫⁻ x in ball (center i) 2, Q (g x) x := by
      refine (hi i (Finset.mem_filter.mp h).1).trans_eq (congrArg (C * ·) ?_)
      exact setLIntegral_congr_fun measurableSet_ball fun x hx =>
        congrArg (fun z => Q z x) (heq i h x hx).symm
    refine (Finset.sum_le_sum hi').trans ?_
    rw [← Finset.mul_sum,← lintegral_biUnion_finset hd (fun _ _ => measurableSet_ball)]
    exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (hw g hg h₁ h₂)) _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun c _ => hh c)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,color_card,nsmul_eq_mul]
  norm_num

def portion (y : Y → X) (U : Set Y) (r : ℝ) (N : ℕ) :=
  {p ∈ U | r+10 < ‖y p‖ ∧ ‖y p‖ ≤ (N:ℝ)}

def patch (y : Y → X) (U : Set Y) (m : Lattice) :=
  {p ∈ U | y p ∈ ball (center m) 1}

omit [MeasurableSpace Y] in
theorem portion_cover (y : Y → X) (U : Set Y) (r : ℝ) (N : ℕ) :
    portion y U r N ⊆ ⋃ m ∈ centers r N, patch y U m := by
  intro p hp
  obtain ⟨m,hm,hx⟩ := covers hp.2.1 hp.2.2
  exact mem_iUnion₂.mpr ⟨m,hm,hp.1,hx⟩

theorem exhaustion {r : ℝ} (y : Y → X) (U : Set Y)
    (h : ∀ N : ℕ, r+10 < N → (∫⁻ p in portion y U r N, f p ∂μ) ≤ B) :
    (∫⁻ p in {p ∈ U | r+10 < ‖y p‖}, f p ∂μ) ≤ B := by
  obtain ⟨N,hN⟩ := exists_nat_gt (r+10)
  let V (n : ℕ) := portion y U r (N+n)
  have he : {p ∈ U | r+10 < ‖y p‖} = ⋃ n, V n := by
    ext p
    rw [mem_iUnion]
    refine ⟨fun hp => ?_,fun ⟨_,h⟩ => ⟨h.1,h.2.1⟩⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ‖y p‖
    exact ⟨n,hp.1,hp.2,hn.le.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))⟩
  have hd : Monotone V := fun i j hij _ hp =>
    ⟨hp.1,hp.2.1,hp.2.2.trans (Nat.cast_le.mpr (Nat.add_le_add_left hij _))⟩
  rw [he,setLIntegral_iUnion_of_directed _ hd.directed_le]
  exact iSup_le fun n => h _ (hN.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _)))

end Curvature.Propagation
