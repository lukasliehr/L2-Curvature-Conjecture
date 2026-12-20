import Curvature.Extension.Classical.Interior.Commutator.Multiplier

/-!
# Support and pointwise control of the commutator

At a fixed point `x` the commutator is exactly the derivative of
`(λ - λ x) • u`. In the product bound the undifferentiated multiplier
therefore vanishes, and every remaining derivative of `u` has lower order.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Classical.Interior

variable {m : ℕ} {u : X → SourceValue}

theorem commutator_jet_smooth (hu : ContDiff ℝ ∞ u) (σ : Fin m → X) :
    ContDiff ℝ ∞ (jet σ u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => X) SourceValue σ).contDiff.contDiffAt.comp x
    (hu.contDiffAt.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + m ≤ ⊤)))

theorem commutator_smooth (H : Shell) (t s : ℝ) (χ : Radial.Transition) (R : ℝ)
    (a : Radial.Dir) (σ : Fin m → X) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (commutator H t s χ R a σ u) := by
  have hh := localMultiplier_smooth H t s χ R a
  exact (commutator_jet_smooth (hh.smul hu) σ).sub (hh.smul (commutator_jet_smooth hu σ))

theorem localMultiplier_support (H : Shell) (χ : Radial.Transition) (R : ℝ) (a : Radial.Dir)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ≤ 1) (hts : t < s) :
    tsupport (localMultiplier H t s χ R a) ⊆ H.stage s :=
  tsupport_mul_subset_left.trans (H.lowCut_support ht hs hts)

theorem commutator_support (H : Shell) (χ : Radial.Transition) (R : ℝ) (a : Radial.Dir)
    (σ : Fin m → X) (u : X → SourceValue) {t s : ℝ} (ht : 0 ≤ t) (hs : s ≤ 1) (hts : t < s) :
    tsupport (commutator H t s χ R a σ u) ⊆ H.stage s := by
  let L := localMultiplier H t s χ R a
  have hL : tsupport L ⊆ H.stage s := localMultiplier_support H χ R a ht hs hts
  apply closure_minimal _ (H.stage_closed s)
  apply Function.support_subset_iff'.mpr
  intro x hx
  have h₁ : iteratedFDeriv ℝ m (fun y => L y • u y) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx
      (hL (tsupport_smul_subset_left L u (tsupport_iteratedFDeriv_subset m h)))
  have h₂ : L x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hL h)
  change iteratedFDeriv ℝ m (fun y => L y • u y) x σ - L x • jet σ u x = 0
  rw [h₁, h₂, zero_smul, sub_zero]
  rfl

theorem commutator_at (H : Shell) (t s : ℝ) (χ : Radial.Transition) (R : ℝ) (a : Radial.Dir)
    (σ : Fin m → X) (hu : ContDiff ℝ ∞ u) (x : X) :
    commutator H t s χ R a σ u x =
      jet σ (fun y => (localMultiplier H t s χ R a y - localMultiplier H t s χ R a x) • u y) x := by
  let L := localMultiplier H t s χ R a
  have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hL : ContDiff ℝ m L := (localMultiplier_smooth H t s χ R a).of_le hn
  have hu' := hu.of_le hn
  have he : (fun y => (L y - L x) • u y) = (L • u) - (L x • u) := by ext; simp [sub_smul]
  change jet σ (L • u) x - L x • jet σ u x = jet σ (fun y => (L y - L x) • u y) x
  rw [he, jet, jet, jet, iteratedFDeriv_sub_apply (g := L x • u) (hL.smul hu').contDiffAt
    (hu'.const_smul (L x)).contDiffAt, iteratedFDeriv_const_smul_apply hu'.contDiffAt]
  rfl

def lowerSize (m : ℕ) (u : X → SourceValue) : X → ℝ :=
  ∑ i ∈ Finset.range m, fun x => ‖iteratedFDeriv ℝ i u x‖

theorem lowerSize_nonneg (m : ℕ) (u : X → SourceValue) (x : X) : 0 ≤ lowerSize m u x := by
  simp only [lowerSize, Finset.sum_apply]
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem commutator_pointwise (H : Shell) (χ : Radial.Transition) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R t s : ℝ} {u : X → SourceValue}, 4 ≤ R → 0 ≤ t → s ≤ 1 → t < s →
      ContDiff ℝ ∞ u → ∀ (a : Radial.Dir) (σ : Fin m → X), UnitDirections σ →
      ∀ x ∈ H.larger.carrier, ‖commutator H t s χ R a σ u x‖ ≤
        C * ((s-t)^m)⁻¹ * lowerSize m u x := by
  choose D hD hd using localMultiplier_bound H χ
  refine ⟨∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * D i,
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hD i), ?_⟩
  intro R t s u hR ht hs hts hu a σ hσ x hx
  let L := localMultiplier H t s χ R a
  have hL : ContDiff ℝ ∞ L := localMultiplier_smooth H t s χ R a
  rw [commutator_at H t s χ R a σ hu x, jet]
  apply (ContinuousMultilinearMap.le_opNorm _ σ).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _ => norm_nonneg _) (fun i _ => hσ i))).trans
  apply (norm_iteratedFDeriv_smul_le (hL.sub (contDiff_const (c := L x))) hu x
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).trans
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hg := sub_pos.mpr hts
  have hn := lowerSize_nonneg m u x
  by_cases h : i = 0
  · subst i
    simp only [norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero, zero_mul]
    have := hD 0
    positivity
  have hiu : ‖iteratedFDeriv ℝ (m-i) u x‖ ≤ lowerSize m u x := by
    simp only [lowerSize, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j u x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  have hiL : ‖iteratedFDeriv ℝ i (L - fun _ => L x) x‖ ≤ D i * ((s-t)^m)⁻¹ := by
    rw [iteratedFDeriv_sub_apply (hL.contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)) contDiffAt_const,
      iteratedFDeriv_const_of_ne h, Pi.zero_apply, sub_zero]
    exact (hd i hR ht hs hts a x hx).trans
      (mul_le_mul_of_nonneg_left (inv_gap_mono ht hs hts hi') (hD i))
  rw [mul_assoc (m.choose i : ℝ) (D i)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hiL (Nat.cast_nonneg _)) hiu
    (norm_nonneg _) (by have := hD i; positivity)

end Curvature.Extension.Classical.Interior
