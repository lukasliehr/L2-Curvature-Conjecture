import Curvature.Green.LogLapse.Bochner.Trace
import Curvature.Green.Truncation

/-!
# A Green weight for a scalar length with smooth square

Step 2 of `st:global-maximal:lapse-W2`. Apply the dyadic estimate to
the square of the cutoff length. The pointwise hypothesis is the
metric bound for the derivative of the square and permits zeros of
the length without choosing a differentiable representative there.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X volumeMeasure)
open Hilbert Hilbert.ManifoldEnergy

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {a b Z D q : M → ℝ} {S A B C : ℝ}

private theorem norm_mul (hg : IsRiemannian I g)
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (x : M) (ha₀ : 0 ≤ a x) (hb₀ : 0 ≤ b x) :
    hg.differentialNorm (a*b) x ≤
      a x * hg.differentialNorm b x + b x * hg.differentialNorm a x := by
  letI : RiemannianBundle (fun q : M => TangentSpace I q) := hg.tangentMetric
  have hn := hg.differentialNorm_nonneg a x
  have hm := hg.differentialNorm_nonneg b x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h (r : M → ℝ) : ‖mvfderiv I r x v‖ ≤ hg.differentialNorm r x * ‖v‖ := by
    have hh := (mfderiv I 𝓘(ℝ) r x).le_opNorm v
    rw [norm_tangentSpace_vectorSpace] at hh
    exact hh
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv I (a*b) x v‖ ≤ _
  rw [mvfderiv_mul (ha.mdifferentiable (by simp) x) (hb.mdifferentiable (by simp) x),
    add_apply,smul_apply,smul_apply,add_mul,mul_assoc,mul_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha₀,Real.norm_of_nonneg hb₀]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) ha₀) (mul_le_mul_of_nonneg_left (h _) hb₀)

private theorem norm_cut_square (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (hq : ContMDiff I 𝓘(ℝ) ∞ q) (x : M) (hb₀ : b x ∈ Icc 0 1) (hZ₀ : 0 ≤ Z x)
    (hD₀ : 0 ≤ D x) (hs : q x = Z x ^ 2) (hd : hg.differentialNorm b x ≤ C)
    (hD : hg.differentialNorm q x ≤ 2 * Z x * D x) :
    hg.differentialNorm (b*b*q) x ≤ 2 * (b x * Z x) * (D x + C * Z x) := by
  have hq₀ : 0 ≤ q x := hs.symm ▸ sq_nonneg _
  have hb₁ := hb₀.1
  have hbb : hg.differentialNorm (b*b) x ≤ b x * C + b x * C :=
    (norm_mul hg hb hb x hb₁ hb₁).trans (add_le_add (mul_le_mul_of_nonneg_left hd hb₁)
      (mul_le_mul_of_nonneg_left hd hb₁))
  refine (norm_mul hg (hb.mul hb) hq x (mul_nonneg hb₁ hb₁) hq₀).trans ?_
  rw [Pi.mul_apply]
  refine (add_le_add (mul_le_mul_of_nonneg_left hD (mul_nonneg hb₁ hb₁))
    (mul_le_mul_of_nonneg_left hbb hq₀)).trans ?_
  rw [hs]
  linear_combination 2 * Z x * D x * (mul_le_of_le_one_left hb₁ hb₀.2)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    (h : SobolevBound hg S) {s : Source hg} (hs : UnitSource s)

include hs in
theorem weight_cutoff (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hc : HasCompactSupport b)
    (hb₀ : ∀ x, b x ∈ Icc 0 1) (hd : ∀ x, hg.differentialNorm b x ≤ C)
    (hm : Measurable Z) (hZ₀ : ∀ x, 0 ≤ Z x) (hD₀ : ∀ x, 0 ≤ D x)
    (hq : ContMDiff I 𝓘(ℝ) ∞ q) (he : ∀ x, q x = Z x ^ 2)
    (hD : ∀ x, hg.differentialNorm q x ≤ 2 * Z x * D x) :
    eLpNorm (fun x => (inverse h s).value x * (b x * Z x)) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (16 / Real.sqrt 3 * S ^ 3) *
        eLpNorm (D + C • Z) 2 (volumeMeasure hg) := by
  let t : tests M := ⟨b*b*q,(hb.mul hb).mul hq,(hc.mul_right (f' := b)).mul_right (f' := q)⟩
  have ht : ⇑(Energy.test h t).value =ᵐ[volumeMeasure hg] fun x => (b x * Z x) ^ 2 := by
    refine (Energy.test_value h t).trans (.of_forall fun x => ?_)
    change b x * b x * q x = (b x * Z x)^2
    rw [he,mul_pow,sq (b x)]
  refine scalar_weight h hs (U := (inverse h s).value) EventuallyEq.rfl (Energy.test h t) ht
    (fun x => mul_nonneg (hb₀ x).1 (hZ₀ x)) (hb.continuous.measurable.mul hm) ?_
  filter_upwards [EnergySpace.test_differential_ae (data hg (frame hg) h) t] with x hx
  change (Energy.test h t).differential x = _ at hx
  rw [hx]
  change ‖d hg (frame hg) t.val x‖ ^ 2 ≤ _
  rw [d_norm]
  change Real.sqrt (f hg t.val x) ^ 2 ≤ _
  rw [f_eq,Real.sq_sqrt (sq_nonneg _)]
  have he' := norm_cut_square hb hq x (hb₀ x) (hZ₀ x) (hD₀ x) (he x) (hd x) (hD x)
  refine (pow_le_pow_left₀ (hg.differentialNorm_nonneg _ _) he' 2).trans_eq ?_
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def weightCost (S C A B : ℝ) := 16 / Real.sqrt 3 * S ^ 3 * (B + C*A)

theorem weightCost_nonneg (hS : 0 ≤ S) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ weightCost S C A B := by unfold weightCost; positivity

include hs in
theorem weight_bound (hb : ContMDiff I 𝓘(ℝ) ∞ b) (hc : HasCompactSupport b)
    (hb₀ : ∀ x, b x ∈ Icc 0 1) (hd : ∀ x, hg.differentialNorm b x ≤ C)
    (hm : Measurable Z) (hZ₀ : ∀ x, 0 ≤ Z x) (hD₀ : ∀ x, 0 ≤ D x)
    (hq : ContMDiff I 𝓘(ℝ) ∞ q) (he : ∀ x, q x = Z x ^ 2)
    (hD : ∀ x, hg.differentialNorm q x ≤ 2 * Z x * D x)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD' : Measurable D)
    (hz : eLpNorm Z 2 (volumeMeasure hg) ≤ ENNReal.ofReal A)
    (hd' : eLpNorm D 2 (volumeMeasure hg) ≤ ENNReal.ofReal B) :
    eLpNorm (fun x => (inverse h s).value x * (b x * Z x)) 2 (volumeMeasure hg) ≤
      ENNReal.ofReal (weightCost S C A B) := by
  have hS := h.1
  refine (weight_cutoff h hs hb hc hb₀ hd hm hZ₀ hD₀ hq he hD).trans ?_
  rw [weightCost,ENNReal.ofReal_mul (by positivity : 0 ≤ 16 / Real.sqrt 3 * S ^ 3),ENNReal.ofReal_add hB (by positivity),
    ENNReal.ofReal_mul hC]
  have hl := eLpNorm_add_le (μ := volumeMeasure hg) hD'.aestronglyMeasurable
    (hm.aestronglyMeasurable.const_smul C) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg hC] at hl
  exact mul_le_mul_right (hl.trans (add_le_add hd' (mul_le_mul_right hz _))) _

end Curvature.Green.LogLapse
