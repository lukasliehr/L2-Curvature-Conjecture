import Curvature.Registration.Prefix.Source.Atoms
import Curvature.Algebra.FactorThree
import Curvature.Algebra.Estimate

/-!
# Finite sums of smooth source components

During Steps 1–4 of `jet:source` retain the continuity of the scalar
components. Each bound refers to the same restricted spacetime
measure, even when individual terms have cancellations.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open WeylArray (sign)
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} {a b : ℝ≥0∞}

structure Bound (μ : Measure X) (f : X → ℝ) (a : ℝ≥0∞) : Prop where
  cont : Continuous f
  norm : eLpNorm f 2 μ ≤ a

namespace Bound

theorem mono (hf : Bound μ f a) (h : a ≤ b) : Bound μ f b :=
  ⟨hf.cont,hf.norm.trans h⟩

theorem congr (hf : Bound μ f a) (h : ∀ x, f x = g x) : Bound μ g a :=
  funext h ▸ hf

theorem zero : Bound μ (fun _ => 0) a := ⟨continuous_const,by simp⟩

theorem add [BorelSpace X] (hf : Bound μ f a) (hg : Bound μ g b) :
    Bound μ (fun x => f x + g x) (a+b) :=
  ⟨hf.cont.add hg.cont,(eLpNorm_add_le hf.cont.aestronglyMeasurable
    hg.cont.aestronglyMeasurable (by norm_num)).trans (add_le_add hf.norm hg.norm)⟩

theorem scale (hf : Bound μ f a) (r : ℝ) :
    Bound μ (fun x => r * f x) (‖r‖ₑ * a) := by
  refine ⟨continuous_const.mul hf.cont,?_⟩
  exact (eLpNorm_const_smul r f 2 μ).trans_le (mul_le_mul_right hf.norm _)

theorem signed (hf : Bound μ f a) (i : Slot) :
    Bound μ (fun x => sign i * f x) a := by
  have hh : ‖sign i‖ₑ = 1 := by unfold sign; split <;> simp
  simpa only [hh,one_mul] using hf.scale (sign i)

theorem signed' (hf : Bound μ f a) (i : Slot) :
    Bound μ (fun x => f x * sign i) a :=
  (hf.signed i).congr fun _ => mul_comm _ _

theorem neg (hf : Bound μ f a) : Bound μ (fun x => -f x) a := by
  simpa using hf.scale (-1)

theorem sub [BorelSpace X] (hf : Bound μ f a) (hg : Bound μ g b) :
    Bound μ (fun x => f x - g x) (a+b) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

variable [BorelSpace X] {ι : Type*} [Fintype ι] {F : ι → X → ℝ}

theorem sum {A : ι → ℝ≥0∞} (h : ∀ i, Bound μ (F i) (A i)) :
    Bound μ (fun x => ∑ i, F i x) (∑ i, A i) := by
  refine ⟨continuous_finsetSum _ (fun i _ => (h i).cont),?_⟩
  rw [show (fun x => ∑ i, F i x) = ∑ i, F i by ext; simp]
  exact (eLpNorm_sum_le (fun i _ => (h i).cont.aestronglyMeasurable) (by norm_num)).trans
    (Finset.sum_le_sum fun i _ => (h i).norm)

theorem uniform (h : ∀ i, Bound μ (F i) a) :
    Bound μ (fun x => ∑ i, F i x) (Fintype.card ι * a) := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    sum (A := fun _ => a) h

theorem four {F : Slot → X → ℝ} (h : ∀ i, Bound μ (F i) a) :
    Bound μ (fun x => ∑ i, F i x) (4*a) := by
  simpa only [Slot,Fintype.card_fin,Nat.cast_ofNat] using uniform h

end Bound
end Curvature.Registration.Prefix.Source
