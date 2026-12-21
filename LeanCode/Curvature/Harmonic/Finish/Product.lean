import Curvature.Harmonic.Finish.Product.Calculus
import Curvature.Harmonic.Finish.Product.Triangle

/-!
# A uniform product estimate for the harmonic correction

For `st:fd019-3:finish-chart`, the linear column keeps coefficient
one. Only the remaining product is estimated by an algebra bound.
All constants are fixed before the choice of direction, compactly
supported coefficient or smooth correction.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish

open Sobolev Extension.Ball.Density
open RicciCoordinates (Mat)

private theorem pair_norm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : X → E} {g : X → F} (hf : Continuous f) (hg : Continuous g)
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2] :
    eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 volume ≤ eLpNorm f p volume * eLpNorm g q volume := by
  simpa only [eLpNorm_norm] using!
    eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 2)
      (μ := volume) hg.norm.aestronglyMeasurable hf.norm.aestronglyMeasurable

private theorem pair_add {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => f x + g x) 2 volume ≤ eLpNorm f 2 volume + eLpNorm g 2 volume :=
  eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num)

private theorem value_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W : X → E} {v : X → F}
    (hs : ContDiff ℝ ∞ W) (hW : h2 univ W < ⊤) (hv : Continuous v) {B : ℝ≥0∞}
    (hb : eLpNorm v 2 volume ≤ B) :
    eLpNorm (fun x => ‖W x‖ * ‖v x‖) 2 volume ≤ ENNReal.ofReal Elliptic.C_X * h2 univ W * B :=
  (pair_norm (p := ⊤) (q := 2) hs.continuous hv).trans (mul_le_mul' (h2_top hs hW) hb)

private theorem gradient_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {v : X → E} {w : X → F}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hV : h2 univ v < ⊤) (hW : h2 univ w < ⊤) :
    eLpNorm (fun x => ‖D₁ v x‖ * ‖D₁ w x‖) 2 volume ≤
      ENNReal.ofReal ((1 + S₃)^2) * h2 univ v * h2 univ w := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  refine (pair_norm (p := 4) (q := 4) (D₁_continuous hv) (D₁_continuous hw)).trans
    ((mul_le_mul' (h2_four hv hV) (h2_four hw hW)).trans_eq ?_)
  rw [ENNReal.ofReal_pow (by linarith [S₃_pos] : (0:ℝ) ≤ 1 + S₃)]
  ring

def productFactor : ℝ := 5 * Elliptic.C_X + 2 * (1 + S₃)^2

theorem productFactor_pos : 0 < productFactor := by
  have := Elliptic.C_X_pos
  unfold productFactor
  positivity

theorem h2_action {P : X → Mat 3} {U : X → X}
    (hP : ContDiff ℝ ∞ P) (hU : ContDiff ℝ ∞ U)
    (hp : h2 univ P < ⊤) (hu : h2 univ U < ⊤) :
    h2 univ (fun x => euclideanOperator (P x) (U x)) ≤
      ENNReal.ofReal productFactor * h2 univ P * h2 univ U := by
  letI := InteriorHessian.frobeniusInner 3
  have h₀ := value_pair hP hp hU.continuous (h2_value U)
  have h₁ := value_pair hP hp (D₁_continuous hU) (h2_first U)
  have h₂ := value_pair hP hp (D₂_continuous hU) (h2_second U)
  have h₁' := value_pair hU hu (D₁_continuous hP) (h2_first P)
  have h₂' := value_pair hU hu (D₂_continuous hP) (h2_second P)
  simp_rw [mul_comm ‖U _‖] at h₁' h₂'
  have hm := gradient_pair hP hU hp hu
  have ha := hP.continuous.norm.mul (D₁_continuous hU).norm
  have hb := (D₁_continuous hP).norm.mul hU.continuous.norm
  have hc := hP.continuous.norm.mul (D₂_continuous hU).norm
  have hd := (D₂_continuous hP).norm.mul hU.continuous.norm
  have he := (D₁_continuous hP).norm.mul (D₁_continuous hU).norm
  have hv := h2_le_sum univ (fun x => euclideanOperator (P x) (U x))
  rw [Measure.restrict_univ] at hv
  refine hv.trans ((add_le_add (add_le_add
    ((eLpNorm_mono_ae_real (.of_forall fun x => action_norm (P x) (U x))).trans h₀)
    ((eLpNorm_mono_ae_real (.of_forall (action_D₁ hP hU))).trans
      ((pair_add ha hb).trans (add_le_add h₁ h₁'))))
    ((eLpNorm_mono_ae_real (.of_forall (action_D₂ hP hU))).trans
      ((pair_add (hc.add he) (he.add hd)).trans (add_le_add
        ((pair_add hc he).trans (add_le_add h₂ hm))
        ((pair_add he hd).trans (add_le_add hm h₂')))))).trans_eq ?_)
  have := Elliptic.C_X_pos
  rw [productFactor, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  ring

theorem product_constant :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ (P : X → Mat 3) (U : X → X) (i : Fin 3),
        ContDiff ℝ ∞ P → HasCompactSupport P → ContDiff ℝ ∞ U → h2 univ U < ⊤ →
        h2 univ (fun x => euclideanOperator (P x) (axis i + U x)) ≤
          h2 univ P + ENNReal.ofReal C * h2 univ P * h2 univ U) ∧
      ∀ U : X → X, ContDiff ℝ ∞ U → h2 univ U < ⊤ →
        ∀ x, ‖U x‖ ≤ C * (h2 univ U).toReal := by
  let C := max 1 (max productFactor Elliptic.C_X)
  refine ⟨C,le_max_left _ _,?_,?_⟩
  · intro P U i hP hk hU hu
    have he : (fun x => euclideanOperator (P x) (axis i + U x)) =
        (fun x => euclideanOperator (P x) (axis i)) + (fun x => euclideanOperator (P x) (U x)) :=
      funext fun x => map_add _ _ _
    rw [he]
    have hb : productFactor ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    refine (h2_add_le (action_smooth hP contDiff_const) (action_smooth hP hU)
      (action_compact hk _) (action_compact hk _)).trans (add_le_add (h2_column hP i) ?_)
    exact (h2_action hP hU (h2_compact hP hk) hu).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _) _)
  · intro U hU hu x
    have hb : Elliptic.C_X ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact (h2_sup hU hu x).trans (mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg)

end Curvature.Harmonic.Finish
