import Curvature.Einstein.Filled.Ordered.Arrays

/-!
# Ordered jets from time derivatives of a state

Part 5, Lemma 27.55 (`st:fd029-6:ordered-jets`). The order is real,
including zero. The same canonical physical class represents the
array under Fourier inclusion from the ceiling order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled

open Sobolev (Hs Complexified)
open Reduction (State)
open Iteration (Curve timeJet size)

namespace Ordered
variable {s j : ℝ} {i : ℕ}

def lower (h : j ≤ s) : Hs.realSpace s 3 (Array i) →L[ℝ] Hs.realSpace j 3 (Array i) :=
  (((Hs.lower (d := 3) (E := Complexified (Array i)) h).restrictScalars ℝ).comp
    (Hs.realSpace s 3 (Array i)).subtypeL).codRestrict _
    (fun u => Hs.lower_mem_realSpace h u.property)

theorem lower_value (hj : 0 ≤ j) (h : j ≤ s) (u : Hs.realSpace s 3 (Array i)) :
    Hs.realPhysical hj (lower h u) = Hs.realPhysical (hj.trans h) u := by
  apply Sobolev.embedL2_injective
  rw [Hs.embedL2_realPhysical,Hs.embedL2_realPhysical]
  change Hs.physical hj (Hs.lower h u.val) = _
  simp only [Hs.physical,ContinuousLinearMap.comp_apply,Hs.lower_trans]

def bound (P : ℕ → ℕ → ℝ) (i m : ℕ) :=
  (Finset.range (i-1+1)).sup' (by simp) (fun k => P k (m+i-1-k))

theorem le_bound (P : ℕ → ℕ → ℝ) (i m : ℕ) {k : ℕ} (hk : k ≤ i-1) :
    P k (m+i-1-k) ≤ bound P i m :=
  Finset.le_sup' (fun k => P k (m+i-1-k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

def RealBound (i : ℕ) (j : ℝ) (hj : 0 ≤ j) (I : Set ℝ) (g : X → Sym 4) (B : ℝ) : Prop :=
  ∃ w : ℝ → Hs.realSpace j 3 (Array i), ContinuousOn w I ∧
    ∀ t ∈ I, (Hs.realPhysical hj (w t) : Iteration.Domain → Array i) =ᵐ[volume] array i g t ∧
      ‖w t‖ ≤ B

end Ordered

theorem ordered_jets {a : ℝ} (ha : 0 < a) {Ω : Set X} (ho : IsOpen Ω) {g : X → Sym 4}
    (hg : ContDiffOn ℝ ∞ g Ω) (hΩ : ∀ s ∈ Icc (-a) a, ∀ x, point s x ∈ Ω)
    {U : Iteration.Field State} (he : ∀ s ∈ Icc (-a) a, ∀ x, StateEquation.state g (point s x) = U s x)
    (hu : Curve (Icc (-a) a) ⊤ U)
    (P : ℕ → ℕ → ℝ)
    (hp : ∀ k m, ∀ t ∈ Icc (-a) a, size m (timeJet a k U t) ≤ P k m)
    {i : ℕ} (hi : 1 ≤ i) {j : ℝ} (hj : 0 ≤ j) :
    Ordered.RealBound i j hj (Icc (-a) a) g (2^(⌈j⌉₊+i) * Ordered.bound P i ⌈j⌉₊) := by
  let m := ⌈j⌉₊
  have hb (k) (hk : k ≤ i-1) (t) (ht : t ∈ Icc (-a) a) :
      size (m+i-1-k) (timeJet a k U t) ≤ Ordered.bound P i m :=
    (hp _ _ _ ht).trans (Ordered.le_bound _ _ _ hk)
  have hn : 0 ≤ Ordered.bound P i m :=
    (Iteration.size_nonneg _ _).trans (hb 0 (Nat.zero_le _) 0 ⟨neg_nonpos.mpr ha.le,ha.le⟩)
  obtain ⟨h,hc⟩ := Ordered.array_bound ha ho hg hΩ he hu hi m hn hb
  have hl : j ≤ (m : ℝ) := Nat.le_ceil j
  refine ⟨Ordered.lower hl ∘ h.atOrder m,
    (Ordered.lower hl).continuous.comp_continuousOn (h.regular m).continuousOn,fun t ht => ?_⟩
  rw [Function.comp_apply,Ordered.lower_value]
  refine ⟨h.represents m ht,?_⟩
  exact (Hs.norm_lower_le hl (h.atOrder m t).val).trans
    ((h.size_comparison m ht).2.trans
      ((mul_le_mul_of_nonneg_left (hc t ht) (by positivity)).trans_eq (by rw [pow_add,mul_assoc])))

end Curvature.Einstein.Filled
