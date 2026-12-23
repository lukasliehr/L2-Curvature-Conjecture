import Curvature.Coulomb.Canonical.Connection
import Curvature.Coulomb.Initial.Weighted
import Curvature.Sobolev.Approximation.Simultaneous

/-!
# The low norms of a metric close to the identity

For `st:coulomb:canonical-lemma`. The Sobolev inequality for `Dg` gives `L⁶`, and interpolation with
`L²` gives all exponents between. With `η ≤ 1/2` the square of `|Dg|` is at most `C η` in `L²`. The
pointwise bounds transfer these estimates to the columns, their connection and the Ricci tensor.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Canonical

open CoordinateDensity (matrix)
open Harmonic (X volumeMeasure ricciSize)
open Sobolev (axis classicalGradient Gradient S₃)

local notation "I" => 𝓘(ℝ, X)

section Orders

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : X → V}

theorem order_one (F : X → V) (p : ℝ≥0∞) :
    orderNorm 1 p F = eLpNorm (classicalGradient F) p volume := by
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [norm_ordered_one, PiLp.norm_eq_of_L2]
  rfl

theorem order_two (hF : ContDiff ℝ ∞ F) (p : ℝ≥0∞) :
    orderNorm 2 p F = eLpNorm (classicalGradient (classicalGradient F)) p volume := by
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [norm_ordered_two, PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  refine Eq.trans ?_ (PiLp.norm_sq_eq_of_L2 _ (classicalGradient (classicalGradient F) x i)).symm
  refine Finset.sum_congr rfl fun j _ => congrArg (‖·‖ ^ 2) ?_
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hg : HasFDerivAt (classicalGradient F) (fderiv ℝ (classicalGradient F) x) x :=
    ((gradient_smooth hF).differentiable (by simp) x).hasFDerivAt
  have h₁ := Chart.hasFDerivAt_eval hd (axis j)
  have h₂ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => V) j).hasFDerivAt.comp x hg
  exact DFunLike.congr_fun (h₁.unique h₂) (axis i)

end Orders

theorem deviation_gradient (g : BilinearField I X) :
    classicalGradient (deviation g) = classicalGradient (matrix g) := by
  funext x
  refine PiLp.ext fun i => ?_
  exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (f := matrix g) (x := x) (1 : Mat₃)) (axis i)

variable {g : BilinearField I X} {k : Field X ℝ 2}

/-- The parts of the size that are used below. -/
theorem size_parts (hg : IsRiemannian I g) : eLpNorm (deviation g) ⊤ volume ≤ eta g k ∧
    eLpNorm (classicalGradient (matrix g)) 2 volume ≤ eta g k ∧
    eLpNorm (classicalGradient (classicalGradient (matrix g))) 2 volume ≤ eta g k := by
  have h₁ := order_one (deviation g) 2
  have h₂ := order_two (deviation_smooth hg) 2
  rw [deviation_gradient] at h₁ h₂
  rw [← h₁, ← h₂, eta]
  exact ⟨le_add_right (le_add_right (le_add_right le_rfl)),
    le_add_right (le_add_right (le_add_left le_rfl)), le_add_right (le_add_left le_rfl)⟩

/-- The sum of the second derivatives and the square of the first ones. -/
def quadratic (g : BilinearField I X) (x : X) : ℝ :=
  ‖classicalGradient (classicalGradient (matrix g)) x‖ + ‖classicalGradient (matrix g) x‖ ^ 2

theorem quadratic_nonneg (g : BilinearField I X) (x : X) : 0 ≤ quadratic g x := by
  unfold quadratic
  positivity

/-- The constant of the exponents between two and six. -/
def lowCost : ℝ := 1 + S₃

theorem lowCost_pos : 0 < lowCost := add_pos one_pos Sobolev.S₃_pos

theorem low_norms (hg : IsRiemannian I g) (h : eta g k ≤ 1/2) :
    (∀ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (classicalGradient (matrix g)) p volume ≤
      ENNReal.ofReal lowCost * eta g k) ∧
    eLpNorm (quadratic g) 2 volume ≤ ENNReal.ofReal (1 + lowCost ^ 2) * eta g k := by
  obtain ⟨-, h₁, h₂⟩ := size_parts (k := k) hg
  have hs : ContDiff ℝ ∞ (matrix g) := matrix_smooth hg
  have hD : ContDiff ℝ ∞ (classicalGradient (matrix g)) := gradient_smooth hs
  have hD' : ContDiff ℝ ∞ (classicalGradient (classicalGradient (matrix g))) := gradient_smooth hD
  have ht : eta g k < ⊤ := h.trans_lt (by simp)
  have hm : MemLp (classicalGradient (matrix g)) 2 volume :=
    ⟨hD.continuous.aestronglyMeasurable, h₁.trans_lt ht⟩
  have hm' : MemLp (classicalGradient (classicalGradient (matrix g))) 2 volume :=
    ⟨hD'.continuous.aestronglyMeasurable, h₂.trans_lt ht⟩
  have hw : Sobolev.HasWeakGradient ⊤ (classicalGradient (matrix g))
      (classicalGradient (classicalGradient (matrix g))) :=
    ⟨hD.continuous.locallyIntegrable.locallyIntegrableOn _, fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn (hD.of_le (by simp)).contDiffOn _⟩
  have h₆ := (Sobolev.Approximation.sobolev_two hm hw hm').2
  have hc : ENNReal.ofReal lowCost = 1 + ENNReal.ofReal S₃ := by
    rw [lowCost, ENNReal.ofReal_add zero_le_one Sobolev.S₃_pos.le, ENNReal.ofReal_one]
  have hp : ∀ p ∈ Icc (2:ℝ≥0∞) 6, eLpNorm (classicalGradient (matrix g)) p volume ≤
      ENNReal.ofReal lowCost * eta g k := fun p hp => by
    refine Initial.between_two_six hD.continuous.aestronglyMeasurable ?_ ?_ hp
    · rw [hc, add_mul, one_mul]
      exact h₁.trans (le_add_right le_rfl)
    · rw [hc, add_mul, one_mul]
      exact h₆.trans ((mul_le_mul_right h₂ _).trans (le_add_left le_rfl))
  refine ⟨hp, ?_⟩
  have h₄ : eLpNorm (fun x => ‖classicalGradient (matrix g) x‖ ^ 2) 2 volume ≤
      ENNReal.ofReal (lowCost ^ 2) * eta g k := by
    have he := eLpNorm_norm_rpow (μ := (volume : Measure X)) (p := 2)
      (classicalGradient (matrix g)) (by norm_num : (0:ℝ) < 2)
    simp only [Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_ofNat] at he
    rw [he, show (2:ℝ≥0∞) * 2 = 4 by norm_num]
    refine (pow_le_pow_left' (hp 4 ⟨by norm_num, by norm_num⟩) 2).trans ?_
    rw [mul_pow, ENNReal.ofReal_pow lowCost_pos.le, sq (eta g k)]
    refine mul_le_mul_right ?_ _
    exact (mul_le_mul_right (h.trans (by simp)) _).trans_eq (mul_one _)
  refine (eLpNorm_add_le (p := 2) hD'.continuous.norm.aestronglyMeasurable
    (hD.continuous.norm.pow 2).aestronglyMeasurable (by norm_num)).trans ?_
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul,
    eLpNorm_norm]
  exact add_le_add h₂ h₄

end Curvature.Coulomb.Canonical
