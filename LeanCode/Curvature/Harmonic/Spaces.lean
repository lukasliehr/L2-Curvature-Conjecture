import Curvature.Harmonic.Chart
import Curvature.Sobolev.Morrey
import Curvature.Weighted.Sums
import Curvature.Weighted.Ordered

/-!
# Ordered weak derivative classes on open three-dimensional sets

`st:harmonic-a:conventions`. Keep the actual Lebesgue classes for
each ordered array, including repeated positions of mixed partials.
The sum norm and the Hilbert square sum are compared on the same jets.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Harmonic

open Weighted (StringIndex directions vol)

abbrev Array (E : Type*) [NormedAddCommGroup E] (j : ℕ) :=
  PiLp 2 (fun _ : StringIndex j => E)

abbrev WeakJet (E : Type*) [NormedAddCommGroup E] (Ω : Weighted.Region) (k : ℕ) (p : ℝ≥0∞) :=
  ∀ j : Fin (k + 1), Lp (Array E j.val) p (vol Ω)

variable {E : Type*} [NormedAddCommGroup E] {Ω : Weighted.Region} {k : ℕ} {p : ℝ≥0∞}

/-- The empty string is the only component of the order-zero jet. -/
def jetValue (v : WeakJet E Ω k p) (x : X) : E := v 0 x default

def IsWeakJet [NormedSpace ℝ E] (v : WeakJet E Ω k p) : Prop :=
  ∀ j : Fin (k + 1), ∀ σ : StringIndex j.val,
    Sobolev.HasWeakDeriv volume Ω (directions σ) (jetValue v) (fun x => v j x σ)

abbrev Wkp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Weighted.Region) (k : ℕ) (p : ℝ≥0∞) := {v : WeakJet E Ω k p // IsWeakJet v}

def Wloc [NormedSpace ℝ E] (Ω : Weighted.Region) (k : ℕ) (p : ℝ≥0∞) (f : X → E) : Prop :=
  ∀ V : Weighted.Region, IsCompact (closure (V : Set X)) →
    closure (V : Set X) ⊆ (Ω : Set X) → ∃ v : Wkp E V k p, jetValue v.val =ᵐ[vol V] f

theorem weakJet_unique [NormedSpace ℝ E] [CompleteSpace E] {u v : Wkp E Ω k p}
    (h : jetValue u.val =ᵐ[vol Ω] jetValue v.val) : u = v := by
  apply Subtype.ext
  funext j
  apply Lp.ext
  have he (σ : StringIndex j.val) := (u.property j σ).eq_of_source (v.property j σ) h
  filter_upwards [ae_all_iff.mpr he] with x hx using PiLp.ext fun σ => hx σ

def sumNorm [Fact (1 ≤ p)] (v : WeakJet E Ω k p) := ∑ j, ‖v j‖

def hilbertJet (v : WeakJet E Ω k 2) :
    PiLp 2 (fun j : Fin (k+1) => Lp (Array E j.val) 2 (vol Ω)) := WithLp.toLp 2 v

theorem hilbert_sq (v : WeakJet E Ω k 2) :
    ‖hilbertJet v‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _

theorem equivalent_norms (v : WeakJet E Ω k 2) :
    ‖hilbertJet v‖ ≤ sumNorm v ∧ sumNorm v ≤ Real.sqrt (k+1) * ‖hilbertJet v‖ := by
  constructor
  · apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [hilbert_sq, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ‖v j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hilbert_sq, sumNorm]
    have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (k+1) => (1:ℝ))
      (fun j => ‖v j‖)
    simpa using hb

/-- Weak convergence uses the Hilbert realization of the ordered jets. -/
def WeakHkLimit [InnerProductSpace ℝ E] (v : ℕ → Wkp E Ω k 2) (u : Wkp E Ω k 2) : Prop :=
  ∀ A : (PiLp 2 (fun j : Fin (k+1) => Lp (Array E j.val) 2 (vol Ω))) →L[ℝ] ℝ,
    Tendsto (fun n => A (hilbertJet (v n).val)) atTop (nhds (A (hilbertJet u.val)))

abbrev holder (D : Set X) (α : ℝ) (u : X → E) := Sobolev.Morrey.seminorm D α u

theorem holder_empty (α : ℝ) (u : X → E) : holder ∅ α u = 0 := by
  simp [holder, Sobolev.Morrey.seminorm]

end Curvature.Harmonic
