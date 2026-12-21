import Curvature.DivCurl.Recovery.Absorption
import Curvature.Analysis.ExtendedNorm

/-!
# A uniform cutoff estimate for a finite list

In Step 1 of `st:a21-intrinsic-recovery:bounds`, only the *cutoff*
derivative norms are known finite at the outset. The estimates below
use the sum of those real norms. The common constant is independent
of the measure space and of the length functions on it.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.DivCurl.Recovery

variable {A J : Type*} [MeasurableSpace A] [Fintype J] {μ : Measure A}

/-- The sum of the weighted second norms of the derivative lengths. -/
def cutoffSum (μ : Measure A) (χ : A → ℝ) (G : J → A → ℝ) : ℝ :=
  ∑ i, (eLpNorm (χ * G i) 2 μ).toReal

theorem cutoffSum_nonneg (μ : Measure A) (χ : A → ℝ) (G : J → A → ℝ) :
    0 ≤ cutoffSum μ χ G :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem cutoff_term_le {G : J → A → ℝ} {χ : A → ℝ} (i : J)
    (hi : eLpNorm (χ * G i) 2 μ < ⊤) :
    eLpNorm (χ * G i) 2 μ ≤ ENNReal.ofReal (cutoffSum μ χ G) := by
  rw [cutoffSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  exact (ENNReal.ofReal_toReal hi.ne).symm.le.trans
    (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun j => ENNReal.ofReal (eLpNorm (χ * G j) 2 μ).toReal) (Finset.mem_univ i))

def sixFactor (n : ℕ) (P Q Z : ℝ) : ℝ := n * P * (1 + Q * Z)

theorem finite_six {χ : A → ℝ} {F G : J → A → ℝ} {P Q Z : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (hχ : Measurable χ) (hF : ∀ i, Measurable (F i)) (hp : ∀ i x, 0 ≤ F i x)
    (hz : eLpNorm (fun x => ∑ i, F i x) 2 μ ≤ ENNReal.ofReal Z)
    (hG : ∀ i, eLpNorm (χ * G i) 2 μ < ⊤)
    (hs : ∀ i, eLpNorm (χ * F i) 6 μ ≤ ENNReal.ofReal P *
      (eLpNorm (χ * G i) 2 μ + ENNReal.ofReal Q * eLpNorm (F i) 2 μ)) :
    eLpNorm (χ * fun x => ∑ i, F i x) 6 μ ≤
      ENNReal.ofReal (sixFactor (Fintype.card J) P Q Z * (1 + cutoffSum μ χ G)) := by
  let X := cutoffSum μ χ G
  have hx : 0 ≤ X := cutoffSum_nonneg _ _ _
  have h₂ (i : J) : eLpNorm (F i) 2 μ ≤ ENNReal.ofReal Z := by
    refine le_trans (eLpNorm_mono fun x => ?_) hz
    rw [Real.norm_of_nonneg (hp i x), Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hp j x)]
    exact Finset.single_le_sum (fun j _ => hp j x) (Finset.mem_univ i)
  have hc (i : J) : eLpNorm (χ * F i) 6 μ ≤ ENNReal.ofReal (P * (X + Q * Z)) := by
    rw [ENNReal.ofReal_mul hP, ENNReal.ofReal_add hx (by positivity), ENNReal.ofReal_mul hQ]
    exact (hs i).trans (mul_le_mul_right (add_le_add (cutoff_term_le i (hG i))
      (mul_le_mul_right (h₂ i) _)) _)
  have ht := Sequence.extended_triangle μ (by norm_num : (1:ℝ≥0∞) ≤ 6) Finset.univ
    (fun i => χ * F i) (fun i _ => hχ.mul (hF i))
  simp only [Pi.mul_apply, ← Finset.mul_sum] at ht
  refine ht.trans ((Finset.sum_le_sum fun i _ => hc i).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sixFactor]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ _ * (1 + X)
  rw [mul_assoc (Fintype.card J : ℝ) P, mul_assoc (Fintype.card J : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hP
  nlinarith only [show 0 ≤ Q * Z * X by positivity]

/-- The derivative, sixth and fourth norms can be bounded by a
single polynomial in the given constants. No root at zero is needed. -/
def listBound (n : ℕ) (P Q Z C : ℝ) : ℝ :=
  let L := sixFactor n P Q Z
  let B := bound C (Z * L^3)
  let Y := L * (1 + B)
  max B (max Y (1 + Z * Y^3))

theorem one_le_listBound (n : ℕ) (P Q Z C : ℝ) : 1 ≤ listBound n P Q Z C :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem fourth_bound {x : ℝ≥0∞} {D : ℝ} (hd : 0 ≤ D) (hx : x^4 ≤ ENNReal.ofReal D) :
    x ≤ ENNReal.ofReal (1 + D) := by
  rcases le_total x 1 with h|h
  · exact h.trans (by simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ 1 + D by linarith))
  · have hh := pow_le_pow_right₀ h (by decide : 1 ≤ (4:ℕ))
    rw [pow_one] at hh
    exact hh.trans (hx.trans (ENNReal.ofReal_le_ofReal (by linarith)))

theorem finite_cutoff {χ : ℕ → A → ℝ} {F G : J → A → ℝ} {P Q Z C : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (hχ : ∀ n, Measurable (χ n)) (hc : ∀ n x, χ n x ∈ Icc (0:ℝ) 1)
    (hl : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hF : ∀ i, Measurable (F i)) (hp : ∀ i x, 0 ≤ F i x)
    (hg : ∀ i, Measurable (G i)) (hG : ∀ n i, eLpNorm (χ n * G i) 2 μ < ⊤)
    (hz : eLpNorm (fun x => ∑ i, F i x) 2 μ ≤ ENNReal.ofReal Z)
    (hs : ∀ᶠ n in atTop, ∀ i, eLpNorm (χ n * F i) 6 μ ≤ ENNReal.ofReal P *
      (eLpNorm (χ n * G i) 2 μ + ENNReal.ofReal Q * eLpNorm (F i) 2 μ))
    (ha : ∀ᶠ n in atTop, cutoffSum μ (χ n) G ^ 2 ≤ C *
      (1 + (eLpNorm (χ n * fun x => ∑ i, F i x) 4 μ).toReal ^ 2 + cutoffSum μ (χ n) G)) :
    let B := ENNReal.ofReal (listBound (Fintype.card J) P Q Z C)
    (∀ i, eLpNorm (G i) 2 μ ≤ B) ∧
    eLpNorm (fun x => ∑ i, F i x) 6 μ ≤ B ∧
    eLpNorm (fun x => ∑ i, F i x) 4 μ ≤ B := by
  let L := sixFactor (Fintype.card J) P Q Z
  have hL : 0 ≤ L := by unfold L sixFactor; positivity
  let B := bound C (Z * L^3)
  have hB : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  let Y := L * (1 + B)
  have hY : 0 ≤ Y := by unfold Y; positivity
  obtain ⟨_,h₆,h₄,hd⟩ := cutoff_bound hZ hL
    (Finset.measurable_fun_sum _ fun i _ => hF i) hχ hc hl hz
    (fun n => cutoffSum_nonneg μ (χ n) G)
    (hs.mono fun n hn => finite_six hP hQ hZ (hχ n) hF hp hz (hG n) hn) ha
  have h₄' : eLpNorm (fun x => ∑ i, F i x) 4 μ ≤ ENNReal.ofReal (1 + Z * Y^3) := by
    apply fourth_bound (by positivity)
    rw [ENNReal.ofReal_mul hZ, ENNReal.ofReal_pow hY]
    exact h₄
  refine ⟨fun i => ?_,h₆.trans (ENNReal.ofReal_le_ofReal
    ((le_max_left _ _).trans (le_max_right _ _))),h₄'.trans
    (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))⟩
  exact (hd (G i) (hg i) (.of_forall fun n => cutoff_term_le i (hG n i))).trans
    (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end Curvature.DivCurl.Recovery
