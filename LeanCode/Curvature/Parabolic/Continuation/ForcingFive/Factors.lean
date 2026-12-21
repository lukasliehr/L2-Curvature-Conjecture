import Curvature.Parabolic.Continuation.ForcingFive.Expansion.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Products in individual forcing terms

Zero-order factors are bounded by one and omitted from the list
used for the slope interpolation inequality. This retains exactly
the weight and leaves the empty product equal to one, including
at zero slope.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Graph (Plane)
open Sobolev (classicalGradient)
open Expansion (Factor Term)

def orders (l : List Factor) : List ℕ :=
  (l.map fun f => f.word.length).filter (fun j => 0 < j)

theorem orders_pos (l : List Factor) : ∀ i ∈ orders l, 0 < i :=
  fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2

theorem orders_length (l : List Factor) : (orders l).length ≤ l.length :=
  List.length_filter_le _ _ |>.trans_eq (List.length_map _)

theorem orders_full {l : List Factor} (h : ∀ f ∈ l, 0 < f.word.length) :
    (orders l).length = l.length := by
  rw [orders,List.filter_eq_self.mpr, List.length_map]
  intro i hi
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
  exact decide_eq_true (h f hf)

theorem orders_sum (l : List Factor) :
    (orders l).sum = (l.map fun f => f.word.length).sum := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    by_cases h : 0 < f.word.length
    · simp [orders,h] at ih ⊢
      exact ih
    · have he := Nat.eq_zero_of_not_pos h
      simpa only [orders,List.map_cons,List.sum_cons,he,List.filter_cons,
        Nat.lt_irrefl,decide_false,Bool.false_eq_true,if_false,zero_add] using ih

theorem orders_weight (t : Term) : (orders t.factors).sum = t.weight := orders_sum _

def lengths (l : List Factor) (r : Plane → ℝ) (x : Plane) :=
  ((orders l).map fun i => Ordered.size i (classicalGradient r) x).prod

theorem lengths_nonneg (l : List Factor) (r : Plane → ℝ) (x : Plane) :
    0 ≤ lengths l r x := by
  unfold lengths
  apply List.prod_nonneg
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact norm_nonneg _

theorem factor_le (f : Factor) (r : Plane → ℝ) (x : Plane) :
    |f.value r x| ≤ Ordered.size f.word.length (classicalGradient r) x := by
  simpa only [Factor.value,Ordered.directions,List.ofFn_get] using
    Ordered.entry_le f.word.get f.comp (classicalGradient r) x

theorem factors_le (l : List Factor) {r : Plane → ℝ} {x : Plane}
    (hp : ‖classicalGradient r x‖ ≤ 1) :
    |(l.map fun f => f.value r x).prod| ≤ lengths l r x := by
  induction l with
  | nil => simp [lengths,orders]
  | cons f l ih =>
    rw [List.map_cons,List.prod_cons,abs_mul]
    by_cases hf : 0 < f.word.length
    · have he : lengths (f::l) r x =
          Ordered.size f.word.length (classicalGradient r) x * lengths l r x := by
        simp [lengths,orders,hf]
      rw [he]
      exact mul_le_mul (factor_le f r x) ih (abs_nonneg _) (norm_nonneg _)
    · have he : lengths (f::l) r x = lengths l r x := by simp [lengths,orders,hf]
      have h := factor_le f r x
      rw [Nat.eq_zero_of_not_pos hf,Ordered.size_zero] at h
      rw [he]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h.trans hp)).trans ih

theorem lengths_zero {t : Term} (h : t.weight = 0) (r : Plane → ℝ) (x : Plane) :
    lengths t.factors r x = 1 := by
  have he : orders t.factors = [] := by
    have hh := (orders_weight t).trans h
    have hp := orders_pos t.factors
    generalize orders t.factors = l at *
    cases l with
    | nil => rfl
    | cons i l =>
      have hi := hp i List.mem_cons_self
      rw [List.sum_cons] at hh
      omega
  rw [lengths,he]
  rfl

/-- A real-valued L² bound always carries integrability. -/
def Estimate (f : Plane → ℝ) (B : ℝ) : Prop :=
  MemLp f 2 volume ∧ lpNorm f 2 volume ≤ B

namespace Estimate

variable {f g : Plane → ℝ} {A B c : ℝ}

theorem mono (hf : Estimate f A) (h : A ≤ B) : Estimate f B :=
  ⟨hf.1,hf.2.trans h⟩

theorem dominate (hg : Estimate g A) (hf : Continuous f) (h : ∀ x, |f x| ≤ g x) :
    Estimate f A :=
  ⟨hg.1.mono' hf.aestronglyMeasurable (.of_forall h),(lpNorm_mono_real hg.1 h).trans hg.2⟩

theorem scale (hf : Estimate f A) (hc : 0 ≤ c) : Estimate (fun x => c * f x) (c*A) := by
  change Estimate (c • f) (c*A)
  refine ⟨hf.1.const_smul c,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hf.2 hc

theorem add (hf : Estimate f A) (hg : Estimate g B) : Estimate (f+g) (A+B) :=
  ⟨hf.1.add hg.1,(lpNorm_add_le hf.1 (by norm_num)).trans (add_le_add hf.2 hg.2)⟩

theorem list_sum {ι : Type*} (l : List ι) (F : ι → Plane → ℝ)
    (h : ∀ i ∈ l, Estimate (F i) A) :
    Estimate (fun x => (l.map fun i => F i x).sum) (l.length * A) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero,zero_mul]
    exact ⟨MemLp.zero, (lpNorm_fun_zero ..).le⟩
  | cons i l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end Estimate
end Curvature.Parabolic.Continuation.ForcingFive
