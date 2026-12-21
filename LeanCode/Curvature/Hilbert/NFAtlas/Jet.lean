import Curvature.Hilbert.NFAtlas.Partial

/-!
# Counting metric derivatives at a single point

A derivative of order k costs a factor Lᵏ, with L ≥ 1 fixed at the
point in question. The product rule preserves this grading. In the
induction of Lemma 6.36 we take Lʲ equal to one plus the size of the
highest derivatives. This retains the linear dependence on that size.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

structure Site where
  U : Set X
  x : X
  L : ℝ
  isOpen : IsOpen U
  mem : x ∈ U
  one : 1 ≤ L

structure Jet (p : Site) (m : ℕ) (C : ℝ) (f : X → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f p.U
  bound : ∀ α : Index, degree α ≤ m → |classicalPartial α f p.x| ≤ C * p.L ^ degree α

namespace Jet

variable {p : Site} {m n : ℕ} {C D : ℝ} {f g : X → ℝ}

theorem value (h : Jet p m C f) : |f p.x| ≤ C := by
  simpa using h.bound 0 (by simp)

theorem nonneg (h : Jet p m C f) : 0 ≤ C := (abs_nonneg _).trans h.value

theorem lower (h : Jet p m C f) (hn : n ≤ m) : Jet p n C f :=
  ⟨h.smooth,fun α hα => h.bound α (hα.trans hn)⟩

theorem mono (h : Jet p m C f) (hC : C ≤ D) : Jet p m D f :=
  ⟨h.smooth,fun α hα => (h.bound α hα).trans
    (mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans p.one) _))⟩

theorem congr (h : Jet p m C f) (he : EqOn f g p.U) : Jet p m C g :=
  ⟨h.smooth.congr he.symm,fun α hα => by
    rw [← partial_congr p.isOpen he α p.mem]; exact h.bound α hα⟩

theorem zero (hf : ContDiffOn ℝ ∞ f p.U) (h : |f p.x| ≤ C) : Jet p 0 C f := by
  refine ⟨hf,fun α hα => ?_⟩
  rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hα)]
  simpa using h

theorem first (h : Jet p (m+1) C f) (i : Fin 3) : Jet p m (C * p.L) (part i f) := by
  refine ⟨part_regular p.isOpen h.smooth i,fun α hα => ?_⟩
  rw [inner_part p.isOpen h.smooth α i p.mem]
  refine (h.bound _ (by rw [Weighted.degree_step]; omega)).trans_eq ?_
  rw [Weighted.degree_step,pow_succ]
  ring

theorem succ (hf : ContDiffOn ℝ ∞ f p.U) (h : |f p.x| ≤ C)
    (hd : ∀ i, Jet p m (C * p.L) (part i f)) : Jet p (m+1) C f := by
  refine ⟨hf,fun α hα => ?_⟩
  by_cases ha : α = 0
  · simpa [ha] using h
  obtain ⟨β,i,rfl⟩ := split_index ha
  rw [Weighted.degree_step] at hα
  rw [← inner_part p.isOpen hf β i p.mem,Weighted.degree_step,pow_succ]
  exact ((hd i).bound β (by omega)).trans_eq (by ring)

theorem add (h : Jet p m C f) (k : Jet p m D g) :
    Jet p m (C + D) (fun y => f y + g y) := by
  refine ⟨h.smooth.add k.smooth,fun α hα => ?_⟩
  rw [partial_add p.isOpen h.smooth k.smooth α p.mem,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.bound _ hα) (k.bound _ hα))

theorem smul (h : Jet p m C f) (a : ℝ) : Jet p m (|a| * C) (fun x => a * f x) := by
  let L : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
  refine ⟨contDiffOn_const.mul h.smooth,fun α hα => ?_⟩
  have he : classicalPartial α (fun y => a * f y) p.x = a * classicalPartial α f p.x :=
    partial_post p.isOpen h.smooth L α p.mem
  rw [he,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound _ hα) (abs_nonneg _)

theorem neg (h : Jet p m C f) : Jet p m C (fun y => -f y) := by
  simpa using h.smul (-1)

theorem sub (h : Jet p m C f) (k : Jet p m D g) :
    Jet p m (C + D) (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type*} [Fintype ι] {u : ι → X → ℝ} (h : ∀ i, Jet p m C (u i)) :
    Jet p m (Fintype.card ι * C) (fun x => ∑ i, u i x) := by
  have hs := fun i => (h i).smooth
  refine ⟨ContDiffOn.sum fun i _ => hs i,fun α hα => ?_⟩
  rw [partial_sum p.isOpen hs α p.mem]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => (h i).bound _ hα)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem mul (h : Jet p m C f) (k : Jet p m D g) :
    Jet p m (2^m * C * D) (fun y => f y * g y) := by
  induction m generalizing C D f g with
  | zero =>
    refine zero (h.smooth.mul k.smooth) ?_
    rw [pow_zero,one_mul,abs_mul]
    exact mul_le_mul h.value k.value (abs_nonneg _) h.nonneg
  | succ m ih =>
    refine succ (h.smooth.mul k.smooth) ?_ fun i => ?_
    · rw [abs_mul]
      exact mul_le_mul (h.value.trans (le_mul_of_one_le_left h.nonneg
        (one_le_pow₀ (by norm_num)))) k.value (abs_nonneg _) (by have := h.nonneg; positivity)
    have hl := ih (h.lower (Nat.le_succ m)) (k.first i)
    have hr := ih (k.lower (Nat.le_succ m)) (h.first i)
    refine ((hl.add hr).mono (D := 2^(m+1)*C*D*p.L) (by rw [pow_succ]; exact le_of_eq (by ring))).congr ?_
    intro y hy
    have hu := p.isOpen.mem_nhds hy
    have h₁ := (h.smooth.contDiffAt hu).differentiableAt (by simp)
    have h₂ := (k.smooth.contDiffAt hu).differentiableAt (by simp)
    exact (DFunLike.congr_fun (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv (axis i)).symm

end Jet
end NFAtlas
end Curvature.ClassicalLapse
