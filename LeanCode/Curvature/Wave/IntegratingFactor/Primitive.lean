import Curvature.Wave.IntegratingFactor.Comparison
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous primitives in the energy inequality

We record the exact increment of each primitive between two points of the
given interval. All restrictions are made before applying interval identities.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace Curvature.Wave

variable {a b : ℝ} {f : ℝ → ℝ}

private theorem subinterval (hf : IntegrableOn f (Icc a b))
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    IntervalIntegrable f volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    (hf.mono_set (Icc_subset_Icc has htb))

private theorem primitive_continuous (hab : a ≤ b) (hf : IntegrableOn f (Icc a b)) :
    ContinuousOn (fun s => ∫ t in a..s, f t) (Icc a b) := by
  rw [← uIcc_of_le hab] at hf ⊢
  exact intervalIntegral.continuousOn_primitive_interval hf

private theorem primitive_sub (hf : IntegrableOn f (Icc a b)) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    (∫ x in a..t, f x) - (∫ x in a..s, f x) = ∫ x in s..t, f x :=
  sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (subinterval hf le_rfl has (hst.trans htb)) (subinterval hf has hst htb)).symm

private theorem primitive_mono (hf : IntegrableOn f (Icc a b))
    (hf₀ : ∀ t ∈ Icc a b, 0 ≤ f t) :
    MonotoneOn (fun s => ∫ t in a..s, f t) (Icc a b) := by
  intro s hs t ht hst
  apply sub_nonneg.mp
  rw [primitive_sub hf hs.1 hst ht.2]
  exact intervalIntegral.integral_nonneg hst fun x hx =>
    hf₀ x (Icc_subset_Icc hs.1 ht.2 hx)

/-- The integrable right-hand side of the energy inequality. -/
def energyRate (E α β : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * α s * E s + β s * Real.sqrt (E s)

variable {E α β : ℝ → ℝ}

theorem integrable_energyRate (hE : AEStronglyMeasurable E (volume.restrict (Icc a b)))
    (hE₀ : ∀ t ∈ Icc a b, 0 ≤ E t) {M : ℝ} (hM : ∀ t ∈ Icc a b, E t ≤ M)
    (hα : IntegrableOn α (Icc a b)) (hβ : IntegrableOn β (Icc a b)) :
    IntegrableOn (energyRate E α β) (Icc a b) := by
  have he : ∀ᵐ t ∂volume.restrict (Icc a b), ‖E t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Real.norm_of_nonneg (hE₀ t ht)] using hM t ht
  have he' : ∀ᵐ t ∂volume.restrict (Icc a b), ‖Real.sqrt (E t)‖ ≤ Real.sqrt M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hM t ht)
  exact ((hα.integrable.const_mul 2).mul_bdd hE he).add
    (hβ.integrable.mul_bdd (Real.continuous_sqrt.comp_aestronglyMeasurable hE) he')

/-- On each closed subinterval the energy is bounded by the terminal
regularized value. No derivative of the measurable function `E` is used. -/
private theorem rate_bound
    (hα : IntegrableOn α (Icc a b)) (hα₀ : ∀ t ∈ Icc a b, 0 ≤ α t)
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hh : IntegrableOn (energyRate E α β) (Icc a b)) {s t u : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hu : 0 ≤ u) (hub : ∀ x ∈ Icc s t, E x ≤ u ^ 2) :
    (∫ x in s..t, energyRate E α β x) ≤
      2 * u ^ 2 * (∫ x in s..t, α x) + u * (∫ x in s..t, β x) := by
  have ha := (subinterval hα has hst htb).const_mul (2 * u ^ 2)
  have hb := (subinterval hβ has hst htb).const_mul u
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ha hb]
  apply intervalIntegral.integral_mono_on hst (subinterval hh has hst htb) (ha.add hb)
  intro x hx
  have hx' := Icc_subset_Icc has htb hx
  have hsqrt := Real.sqrt_le_sqrt (hub x hx)
  rw [Real.sqrt_sq hu] at hsqrt
  unfold energyRate
  rw [mul_right_comm 2, mul_comm (β x)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hub x hx) (by norm_num)) (hα₀ x hx'))
    (mul_le_mul_of_nonneg_right hsqrt (hβ₀ x hx'))

theorem regularized_bound (hab : a ≤ b) (hE₀ : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hα : IntegrableOn α (Icc a b)) (hα₀ : ∀ t ∈ Icc a b, 0 ≤ α t)
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hh : IntegrableOn (energyRate E α β) (Icc a b))
    (hE : ∀ t ∈ Icc a b, E t ≤ E a + ∫ x in a..t, energyRate E α β x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ t ∈ Icc a b, Real.sqrt (E a + (∫ x in a..t, energyRate E α β x) + δ) ≤
      Real.exp ((1 + δ) ^ 2 * ∫ x in a..t, α x) *
        (Real.sqrt (E a + δ) + (1 + δ) / 2 * ∫ x in a..t, β x) := by
  let R (t : ℝ) := E a + ∫ x in a..t, energyRate E α β x
  let U (t : ℝ) := Real.sqrt (R t + δ)
  have hm : MonotoneOn R (Icc a b) := by
    have hm' := primitive_mono hh (fun x hx => add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (hα₀ x hx)) (hE₀ x hx))
      (mul_nonneg (hβ₀ x hx) (Real.sqrt_nonneg _)))
    exact fun _ hs _ ht hst => add_le_add le_rfl (hm' hs ht hst)
  have hp (s : ℝ) (hs : s ∈ Icc a b) : 0 < R s + δ :=
    add_pos_of_nonneg_of_pos ((hE₀ s hs).trans (hE s hs)) hδ
  have hu : ContinuousOn U (Icc a b) :=
    ((continuousOn_const.add (primitive_continuous hab hh)).add continuousOn_const).sqrt
  have hsq (s : ℝ) (hs : s ∈ Icc a b) : U s ^ 2 = R s + δ := Real.sq_sqrt (hp s hs).le
  have hinit : Real.sqrt (E a + δ) = U a := by simp [U, R]
  rw [hinit]
  apply root_comparison (lt_add_of_pos_right _ hδ) hu
    (primitive_continuous hab hα) (primitive_continuous hab hβ) (by simp) (by simp)
    (fun s hs => Real.sqrt_pos.mpr (hp s hs))
    (fun _ hs _ ht hst => Real.sqrt_le_sqrt (add_le_add (hm hs ht hst) le_rfl))
    (primitive_mono hα hα₀) (primitive_mono hβ hβ₀)
  intro s hs t ht hst
  have hbound (x : ℝ) (hx : x ∈ Icc s t) : E x ≤ U t ^ 2 := by
    have hx' := Icc_subset_Icc hs.1 ht.2 hx
    rw [hsq t ht]
    exact (hE x hx').trans ((hm hx' ht hx.2).trans (le_add_of_nonneg_right hδ.le))
  have hd : U t ^ 2 - U s ^ 2 = ∫ x in s..t, energyRate E α β x := by
    rw [hsq t ht, hsq s hs, add_sub_add_right_eq_sub]
    unfold R
    rw [add_sub_add_left_eq_sub]
    exact primitive_sub hh hs.1 hst ht.2
  rw [hd, primitive_sub hα hs.1 hst ht.2, primitive_sub hβ hs.1 hst ht.2]
  exact rate_bound hα hα₀ hβ hβ₀ hh hs.1 hst ht.2 (Real.sqrt_nonneg _) hbound

end Curvature.Wave
