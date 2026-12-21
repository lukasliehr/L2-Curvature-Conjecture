import Curvature.Harmonic.Finish.Coefficient.Chain
import Curvature.Harmonic.Finish.Coefficient.Majorant

/-!
# Localizing the density matrix

For `st:fd019-3:coefficient` multiply the difference from the identity
by the radial cutoff. All derivatives at points outside the chart are
computed from the zero germ of that difference.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open RicciCoordinates (Mat)

namespace Coefficient

open RadialCutoff (η c₀ c₀_ge)

variable {g : X → Mat 3} {x : X}

theorem pointwise (hs : ContDiffOn ℝ ∞ g (ball 0 4))
    (hb : beta g ≤ ENNReal.ofReal (1 / 4)) (hx : x ∈ ball 0 4) :
    ‖g x - 1‖ ≤ (beta g).toReal ∧ ‖g x - 1‖ ≤ 1 / 4 := by
  have ht := hb.trans_lt ENNReal.ofReal_lt_top
  have he : ‖g x - 1‖ ≤ (beta g).toReal := by
    refine continuous_bound (f := g - 1) isOpen_ball (hs.continuousOn.sub continuousOn_const)
      ENNReal.toReal_nonneg ?_ hx
    rw [ENNReal.ofReal_toReal ht.ne]
    exact le_add_left le_rfl
  exact ⟨he, he.trans (ENNReal.toReal_le_of_le_ofReal (by norm_num) hb)⟩

def θ : X → ℝ := η 0 (7/2) (15/4)
def perturb (g : X → Mat 3) : X → Mat 3 := θ • (densityMatrix ∘ g - 1)

private def K₁ := c₀ * ((15/4:ℝ) - 7/2)⁻¹
private def K₂ := c₀ * (((15/4:ℝ) - 7/2)⁻¹)^2

private theorem cutoff :
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ ball 0 (15/4) ∧
    (∀ x, θ x ∈ Icc (0:ℝ) 1) ∧ EqOn θ (fun _ => 1) (ball 0 (7/2)) ∧
    ∀ x, ‖D₁ θ x‖ ≤ K₁ ∧ ‖D₂ θ x‖ ≤ K₂ :=
  radial_cutoff (Or.inr rfl) _ (by norm_num) (by norm_num)

theorem support (g : X → Mat 3) : tsupport (perturb g) ⊆ ball 0 (15/4) :=
  (tsupport_smul_subset_left θ _).trans cutoff.2.2.1

theorem compact (g : X → Mat 3) : HasCompactSupport (perturb g) := cutoff.2.1.smul_right

theorem agrees (g : X → Mat 3) :
    EqOn (1 + perturb g) (densityMatrix ∘ g) (ball 0 (7/2)) := by
  intro x hx
  change (1:Mat 3) + θ x • (densityMatrix (g x) - 1) = _
  rw [cutoff.2.2.2.2.1 hx,one_smul,add_sub_cancel]
  rfl

theorem symmetric (h : ∀ x ∈ ball 0 4, (g x).IsSymm) (x : X) :
    ((1 + perturb g) x).IsSymm := by
  refine Matrix.isSymm_one.add ?_
  by_cases hx : x ∈ ball (0 : X) 4
  · exact ((density_symmetric (h x hx)).sub Matrix.isSymm_one).smul (θ x)
  · have hn : x ∉ tsupport (perturb g) :=
      fun he => hx (ball_subset_ball (by norm_num) (support g he))
    rw [image_eq_zero_of_notMem_tsupport hn]
    exact Matrix.isSymm_zero

private theorem local_smooth (hs : ContDiffOn ℝ ∞ g (ball 0 4))
    (hp : ∀ x ∈ ball 0 4, (g x).PosDef) (hx : x ∈ ball 0 4) :
    ContDiffAt ℝ ∞ (densityMatrix ∘ g - 1) x :=
  ((density_smooth (hp x hx)).comp x (hs.contDiffAt (isOpen_ball.mem_nhds hx))).sub contDiffAt_const

theorem smooth (hs : ContDiffOn ℝ ∞ g (ball 0 4)) (hp : ∀ x ∈ ball 0 4, (g x).PosDef) :
    ContDiff ℝ ∞ (perturb g) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ ball (0 : X) 4
  · exact cutoff.1.contDiffAt.smul (local_smooth hs hp hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun he =>
        hx (ball_subset_ball (by norm_num) (support g he))))

private def cost := 1 + 2 * K₁ + K₂

private theorem cost_ge : 1 ≤ cost := by
  have := zero_lt_one.trans_le c₀_ge
  unfold cost K₁ K₂
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem local_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {M : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (h₀ : ‖f x‖ ≤ M) (h₁ : ‖D₁ f x‖ ≤ M) (h₂ : ‖D₂ f x‖ ≤ M) :
    ‖(θ • f) x‖ ≤ cost * M ∧ ‖D₁ (θ • f) x‖ ≤ cost * M ∧ ‖D₂ (θ • f) x‖ ≤ cost * M := by
  have hM := (norm_nonneg _).trans h₀
  obtain ⟨ha,hb⟩ := cutoff.2.2.2.2.2 x
  have hθ : ‖θ x‖ ≤ 1 := (Real.norm_of_nonneg (cutoff.2.2.2.1 x).1).trans_le (cutoff.2.2.2.1 x).2
  have ha₀ := (norm_nonneg _).trans ha
  have hb₀ := (norm_nonneg _).trans hb
  refine ⟨?_,?_,?_⟩
  · change ‖θ x • f x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hθ.trans cost_ge) h₀ (norm_nonneg _) (zero_le_one.trans cost_ge)
  · refine (D₁_smul_bound cutoff.1.contDiffAt hf).trans
      ((add_le_add (mul_le_mul hθ h₁ (norm_nonneg _) zero_le_one)
        (mul_le_mul ha h₀ (norm_nonneg _) ha₀)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold cost; linarith) hM
  · refine (D₂_smul_bound cutoff.1.contDiffAt hf).trans
      ((add_le_add (add_le_add (mul_le_mul hθ h₂ (norm_nonneg _) zero_le_one)
        (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) h₁ (norm_nonneg _) (by positivity)))
        (mul_le_mul hb h₀ (norm_nonneg _) hb₀)).trans_eq ?_)
    rw [← add_mul, ← add_mul]
    rfl

theorem perturb_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ {g : X → Mat 3},
    ContDiffOn ℝ ∞ g (ball 0 4) → (∀ x ∈ ball 0 4, (g x).IsSymm) →
    beta g ≤ ENNReal.ofReal (1 / 4) →
    eLpNorm (perturb g) ⊤ volume ≤ ENNReal.ofReal C * beta g ∧
    h2 univ (perturb g) ≤ ENNReal.ofReal (3 * C * majorantFactor) * beta g := by
  obtain ⟨C,hC,h⟩ := density_jets
  have hc := zero_lt_one.trans_le hC
  have hK := one_le_mul_of_one_le_of_one_le cost_ge hC
  refine ⟨cost * C,hK,?_⟩
  intro g hs hsym hb
  have hβ : beta g ≠ ⊤ := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hp (x : X) (hx : x ∈ ball (0 : X) 4) :=
    positive_of_close (hsym x hx) (pointwise hs hb hx).2
  have hj (x) (hx : x ∈ ball (0 : X) 4) :=
    h (hs.contDiffAt (isOpen_ball.mem_nhds hx)) (hsym x hx) (pointwise hs hb hx).2
  constructor
  · have hm : 0 ≤ cost * C * (beta g).toReal := mul_nonneg (zero_le_one.trans hK)
      ENNReal.toReal_nonneg
    rw [eLpNorm_exponent_top, ← ENNReal.ofReal_toReal hβ, ← ENNReal.ofReal_mul (zero_le_one.trans hK)]
    apply eLpNormEssSup_le_of_ae_bound
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ ball (0:X) 4
    · have hθ : ‖θ x‖ ≤ 1 :=
        (Real.norm_of_nonneg (cutoff.2.2.2.1 x).1).trans_le (cutoff.2.2.2.1 x).2
      change ‖θ x • (densityMatrix (g x) - 1)‖ ≤ _
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (hθ.trans cost_ge)
        ((hj x hx).1.trans (mul_le_mul_of_nonneg_left (pointwise hs hb hx).1 hc.le))
        (norm_nonneg _) (zero_le_one.trans cost_ge)
    · have hn : x ∉ tsupport (perturb g) :=
        fun he => hx (ball_subset_ball (by norm_num) (support g he))
      rwa [image_eq_zero_of_notMem_tsupport hn, norm_zero]
  · have hm := majorant_two hs hb
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (zero_le_one.trans hK)), mul_assoc]
    refine le_trans (h2_global (W := majorant g) measurableSet_ball
      (support g) (zero_le_one.trans hK) ?_) (mul_le_mul_right hm _)
    intro x hx
    have hu : x ∈ ball (0:X) 4 := ball_subset_ball (by norm_num) hx
    obtain ⟨h₀,h₁,h₂⟩ := hj x hu
    obtain ⟨hm₀,hm₁,hm₂⟩ := majorant_le g x
    rw [mul_assoc]
    exact local_bound (local_smooth hs hp hu)
      (h₀.trans (mul_le_mul_of_nonneg_left hm₀ hc.le))
      (h₁.trans (mul_le_mul_of_nonneg_left hm₁ hc.le))
      (h₂.trans (mul_le_mul_of_nonneg_left hm₂ hc.le))

end Coefficient
end Curvature.Harmonic.Finish
