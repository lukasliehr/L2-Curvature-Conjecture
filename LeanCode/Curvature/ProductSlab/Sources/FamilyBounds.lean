import Curvature.ProductSlab.Sources.Entries

/-!
# Mixed norms of the values of tagged families

For `st:fm158-1:source-products`. A continuous function with a bound of its mixed norm is multiplied
with Hölder's inequality. The bounds pass to unions and products of families, and to source lists
with the sum of the suprema of the coefficients on `[1/2,3/2]` as the factor.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Family SourceList evalAt weight weight_nonneg abs_evalAt_le bound bound_nonneg)
open Fields (len_unit mixed_mono mixed_two_top)
open Framed (len len_nonneg)

variable {s : ℝ} {B : Fields s} {h z h₁ h₂ z₁ z₂ : ℝ≥0∞} {f g : ChartPoint → ℝ} {a b c : ℝ}

/-- A continuous function with a bound of its mixed norm. The norm of a function is the one of the
array with a single entry. -/
structure MixedBound (B : Fields s) (h z : ℝ≥0∞) (f : ChartPoint → ℝ) (c : ℝ) : Prop where
  cont : ContinuousOn f (slab s)
  nonneg : 0 ≤ c
  le : B.mixed h z (fun _ : Unit => f) ≤ ENNReal.ofReal c

namespace MixedBound

theorem of_len {ι : Type*} [Fintype ι] {U : ι → ChartPoint → ℝ} (hf : ContinuousOn f (slab s))
    (hc : 0 ≤ c) (hU : B.mixed h z U ≤ ENNReal.ofReal c) (hle : ∀ y ∈ slab s, |f y| ≤ len U y) :
    MixedBound B h z f c :=
  ⟨hf,hc,(mixed_mono fun y hy => (len_unit f y).trans_le (hle y hy)).trans hU⟩

theorem weaken (H : MixedBound B h z f a) (hab : a ≤ b) : MixedBound B h z f b :=
  ⟨H.cont,H.nonneg.trans hab,H.le.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem two_top (hs : s ≤ 1) (H : MixedBound B ⊤ z f a) : MixedBound B 2 z f a :=
  ⟨H.cont,H.nonneg,(mixed_two_top hs z _).trans H.le⟩

theorem mul (H : B.MetricFamily) (hf : MixedBound B h₁ z₁ f a) (hg : MixedBound B h₂ z₂ g b)
    (hz : z₁⁻¹ + z₂⁻¹ = z⁻¹) (hh : h₁⁻¹ + h₂⁻¹ = h⁻¹) (h₀ : h₁ ≠ 0) (h₀' : h₂ ≠ 0) :
    MixedBound B h z (fun y => f y * g y) (a*b) where
  cont := hf.cont.mul hg.cont
  nonneg := mul_nonneg hf.nonneg hg.nonneg
  le := by
    rw [ENNReal.ofReal_mul hf.nonneg]
    exact (H.mixed_product (U := fun _ : Unit => f) (V := fun _ : Unit => g)
      (.of_continuous fun _ => hf.cont) (.of_continuous fun _ => hg.cont)
      (fun y _ => by rw [len_unit,len_unit,len_unit,abs_mul]) hz hh h₀ h₀').trans
        (mul_le_mul' hf.le hg.le)

theorem add (H : B.MetricFamily) (hf : MixedBound B h z f a) (hg : MixedBound B h z g b)
    (hz : 1 ≤ z) (hh : 1 ≤ h) : MixedBound B h z (fun y => f y + g y) (a+b) where
  cont := hf.cont.add hg.cont
  nonneg := add_nonneg hf.nonneg hg.nonneg
  le := by
    refine (H.mixed_pair (W := fun _ : Unit => fun y => f y + g y) (U := fun _ : Unit => f)
      (V := fun _ : Unit => g) (fun _ => hf.cont) (fun _ => hg.cont) zero_le_one zero_le_one hz hh
      fun y _ => ?_).trans ?_
    · rw [len_unit,len_unit,len_unit,one_mul,one_mul]
      exact abs_add_le _ _
    · rw [ENNReal.ofReal_one,one_mul,one_mul,ENNReal.ofReal_add hf.nonneg hg.nonneg]
      exact add_le_add hf.le hg.le

/-- A bounded coefficient. -/
theorem coefficient (H : B.MetricFamily) (hf : MixedBound B h z f a) (hh : h ≠ 0)
    (hg : ContinuousOn g (slab s)) (hc : 0 ≤ c) (hgc : ∀ y ∈ slab s, |g y| ≤ c) :
    MixedBound B h z (fun y => g y * f y) (c*a) where
  cont := hg.mul hf.cont
  nonneg := mul_nonneg hc hf.nonneg
  le := by
    rw [ENNReal.ofReal_mul hc]
    refine (H.mixed_scale (V := fun _ : Unit => f) (.of_continuous fun _ => hf.cont) hc hh
      fun y hy => ?_).trans (mul_le_mul_right hf.le _)
    rw [len_unit,len_unit,abs_mul]
    exact mul_le_mul_of_nonneg_right (hgc y hy) (abs_nonneg _)

theorem zero : MixedBound B h z (fun _ => 0) 0 where
  cont := continuousOn_const
  nonneg := le_rfl
  le := by
    have h₀ : (fun x : Bel.ChartSpace => √(∑ _i : Unit, (0:ℝ) ^ 2)) = 0 := by
      funext x
      simp
    simp only [Fields.mixed,h₀,eLpNorm_zero,ENNReal.ofReal_zero]
    exact (eLpNorm_zero' (ε := ℝ≥0∞)).le

end MixedBound

/-- A common bound of the values of a family. -/
def FamilyBound (B : Fields s) (S : Family) (h z : ℝ≥0∞) (c : ℝ) : Prop :=
  ∀ i : S.Index, MixedBound B h z (B.value S i) c

namespace FamilyBound

variable {S S' : Family}

theorem weaken (H : FamilyBound B S h z a) (hab : a ≤ b) : FamilyBound B S h z b :=
  fun i => (H i).weaken hab

theorem two_top (hs : s ≤ 1) (H : FamilyBound B S ⊤ z a) : FamilyBound B S 2 z a :=
  fun i => (H i).two_top hs

theorem union (H : FamilyBound B S h z a) (H' : FamilyBound B S' h z a) :
    FamilyBound B (S + S') h z a := by
  rintro (i | i)
  exacts [H i,H' i]

theorem prod (hB : B.MetricFamily) (H : FamilyBound B S h₁ z₁ a) (H' : FamilyBound B S' h₂ z₂ b)
    (hz : z₁⁻¹ + z₂⁻¹ = z⁻¹) (hh : h₁⁻¹ + h₂⁻¹ = h⁻¹) (h₀ : h₁ ≠ 0) (h₀' : h₂ ≠ 0) :
    FamilyBound B (S * S') h z (a*b) := fun i => (H i.1).mul hB (H' i.2) hz hh h₀ h₀'

/-- The derivatives of the two parts of a union. -/
theorem union_T (H : FamilyBound B S.T h z a) (H' : FamilyBound B S'.T h z a) :
    FamilyBound B (S + S').T h z a := by
  rintro (i | i)
  exacts [H i,H' i]

theorem union_d (H : FamilyBound B S.d h z a) (H' : FamilyBound B S'.d h z a) :
    FamilyBound B (S + S').d h z a := by
  rintro ⟨l,i | i⟩
  exacts [H (l,i),H' (l,i)]

end FamilyBound

/-- A Laurent polynomial in a positive continuous lapse is continuous. -/
theorem evalAt_continuousOn (p : LaurentPolynomial ℝ) {n : ChartPoint → ℝ}
    (hn : ContinuousOn n (slab s)) (hn₀ : ∀ y ∈ slab s, 0 < n y) :
    ContinuousOn (fun y => evalAt p (n y)) (slab s) :=
  continuousOn_finsetSum _ fun r _ => continuousOn_const.mul
    (hn.zpow₀ r fun y hy => .inl (hn₀ y hy).ne')

/-- The evaluation of a source list costs the sum of the suprema of the coefficients. -/
theorem FamilyBound.evalList {S : Family} (hB : B.MetricFamily) (H : FamilyBound B S h z c)
    (hc : 0 ≤ c) (hz : 1 ≤ z) (hh : 1 ≤ h) (hn : ContinuousOn B.n (slab s))
    (hn₁ : ∀ y ∈ slab s, B.n y ∈ Icc (1/2:ℝ) (3/2)) (L : SourceList S) :
    MixedBound B h z (B.evalList L) (weight L * c) := by
  induction L with
  | nil => exact MixedBound.zero.weaken (mul_nonneg (weight_nonneg []) hc)
  | cons x L ih =>
    have h₁ := (H x.1).coefficient hB (zero_lt_one.trans_le hh).ne'
      (evalAt_continuousOn x.2 hn fun y hy => one_half_pos.trans_le (hn₁ y hy).1)
      (bound_nonneg x.2) fun y hy => abs_evalAt_le x.2 (hn₁ y hy)
    have h₂ := (h₁.add hB ih hz hh).weaken (b := weight (x :: L) * c) (by
      rw [← add_mul]
      exact le_rfl)
    exact h₂

end Curvature.Optical.Lapse
