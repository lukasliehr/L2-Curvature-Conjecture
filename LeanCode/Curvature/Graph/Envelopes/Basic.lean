import Curvature.Graph.Strip
import Curvature.Graph.Background.Integration

/-!
# Envelope sums on the fixed strip

For `st:fd030-3:coefficients`, use the same path maxima in the
coefficient estimates and in their weighted Lebesgue norms.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal NNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Envelopes

open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (maximum maximum_nonneg maximum_continuous)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z)

def orders (m : ℕ) := Finset.Icc 2 (max 2 (m+1))

def H (m : ℕ) (x : X) :=
  maximum O α i 1 x ^ 2 + ∑ j ∈ orders m, maximum O α i j x

theorem H_continuous (m : ℕ) : Continuous (H O α i m) :=
  ((maximum_continuous O α i 1).pow 2).add
    (continuous_finsetSum _ fun j _ => maximum_continuous O α i j)

theorem two_le_H (m : ℕ) (x : X) :
    maximum O α i 2 x + maximum O α i 1 x ^ 2 ≤ H O α i m x := by
  rw [H,add_comm]
  exact add_le_add le_rfl (Finset.single_le_sum (f := fun j => maximum O α i j x)
    (fun j _ => maximum_nonneg O α i j x) (Finset.mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩))

theorem H_nonneg (m : ℕ) (x : X) : 0 ≤ H O α i m x :=
  (add_nonneg (maximum_nonneg O α i 2 x) (sq_nonneg _)).trans (two_le_H O α i m x)

def pointCost (Z : Plan L Λ M) (B : ℕ → ℝ) (m : ℕ) := Z.c.jet B 1 ^ 2 + ∑ j ∈ orders m, Z.c.jet B j

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem pointCost_congr (Z : Plan L Λ M) (B : ℕ → ℝ) {B' : ℕ → ℝ} (m : ℕ)
    (he : ∀ j, 3 ≤ j → j ≤ max 3 (m+2) → B j = B' j) : pointCost Z B m = pointCost Z B' m := by
  have ha := Z.c.jet_congr (B := B) (B' := B') (le_refl 1) (fun j hj hj' => by omega)
  rw [pointCost,pointCost,ha]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  exact Z.c.jet_congr (by omega) (fun k h₀ hk => he k h₀ (by omega))

theorem H_le (m : ℕ) (x : X) : H O α i m x ≤ pointCost Z B m :=
  add_le_add (pow_le_pow_left₀ (maximum_nonneg O α i 1 x)
    (Strip.maximum_le O α i (le_refl 1) x) 2)
    (Finset.sum_le_sum fun j hj => Strip.maximum_le O α i
      ((by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hj).1) x)

section Interpolate

variable {μ : Measure X} {f : X → ℝ} {C : ℝ≥0∞}

theorem power_eq {n : ℕ} (hn : 0 < n) :
    eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
  simpa only [NNReal.coe_natCast,ENNReal.coe_natCast,ENNReal.rpow_natCast] using
    eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (n : ℝ≥0)) (by positivity)

theorem interpolate (hC : C < ⊤) (h₂ : eLpNorm f 2 μ ≤ C)
    (htop : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) (n : ℕ) (hn : 2 ≤ n) : eLpNorm f n μ ≤ C := by
  apply (ENNReal.pow_le_pow_left_iff (show n ≠ 0 by omega)).mp
  rw [power_eq (by omega)]
  have he : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using power_eq (f := f) (μ := μ) (show 0 < 2 by decide)
  calc
    _ ≤ ∫⁻ x, C ^ (n-2) * ‖f x‖ₑ^2 ∂μ := by
      refine lintegral_mono_ae (htop.mono fun x hx => ?_)
      exact le_trans (le_of_eq (by rw [← pow_add,Nat.sub_add_cancel hn]))
        (mul_le_mul_left (ENNReal.pow_le_pow_left (n := n-2) hx) (‖f x‖ₑ^2))
    _ = C ^ (n-2) * eLpNorm f 2 μ ^ 2 := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC.ne),he]
    _ ≤ C ^ n := (mul_le_mul_right (ENNReal.pow_le_pow_left h₂) _).trans_eq
      (by rw [← pow_add,Nat.sub_add_cancel hn])

end Interpolate

variable {U : Spaces.Patch} {β : ℝ} {f : X → ℝ} {C : ℝ≥0∞}

/-- The first envelope is allowed to have only a weighted sixth norm. -/
structure Control (U : Spaces.Patch) (β : ℝ) (f : X → ℝ) (C : ℝ≥0∞) : Prop where
  finite : C < ⊤
  sup : ∀ᵐ x ∂U.μ, ‖f x‖ₑ ≤ C
  two : eLpNorm f 2 U.μ ≤ C
  six : eLpNorm (U.weighted β f) 6 U.μ ≤ C

def lSize (U : Spaces.Patch) (β : ℝ) (f : X → ℝ) :=
  eLpNorm f 2 U.μ + eLpNorm f ⊤ U.μ + eLpNorm (U.weighted β f) 6 U.μ + eLpNorm f 4 U.μ

def hSize (U : Spaces.Patch) (β : ℝ) (f : X → ℝ) :=
  eLpNorm (U.weighted β f) 2 U.μ + eLpNorm f 4 U.μ + eLpNorm (U.weighted β f) 6 U.μ

namespace Control

theorem of_weighted (hC : C < ⊤) (hw : ∀ x ∈ U.D, 1 ≤ U.w x) (hb : 0 ≤ β)
    (h₂ : eLpNorm (U.weighted β f) 2 U.μ ≤ C)
    (htop : ∀ᵐ x ∂U.μ, ‖U.weighted β f x‖ₑ ≤ C) : Control U β f C := by
  have he : ∀ᵐ x ∂U.μ, ‖f x‖ ≤ ‖U.weighted β f x‖ := by
    filter_upwards [ae_restrict_mem U.D.isOpen.measurableSet] with x hx
    rw [Spaces.Patch.weighted,norm_smul,Real.norm_of_nonneg
      (Real.rpow_nonneg (U.positive x hx).le _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (hw x hx) hb)
  refine ⟨hC,?_,(eLpNorm_mono_ae he).trans h₂,?_⟩
  · filter_upwards [he,htop] with x hx hy
    exact (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx :
      ‖f x‖ₑ ≤ ‖U.weighted β f x‖ₑ).trans hy
  · simpa using interpolate hC h₂ htop 6 (by norm_num)

variable (h : Control U β f C)
include h

theorem three : eLpNorm f 3 U.μ ≤ C := by
  simpa using interpolate h.finite h.two h.sup 3 (by norm_num)

theorem four : eLpNorm f 4 U.μ ≤ C := by
  simpa using interpolate h.finite h.two h.sup 4 (by norm_num)

theorem total : lSize U β f ≤ 4*C := by
  have ht : eLpNorm f ⊤ U.μ ≤ C := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound h.sup
  exact (add_le_add (add_le_add (add_le_add h.two ht) h.six) h.four).trans_eq (by ring)

end Control

theorem weighted_measurable (U : Spaces.Patch) (hf : Continuous f) (β : ℝ) :
    AEStronglyMeasurable (U.weighted β f) U.μ :=
  ((U.smooth.continuousOn.rpow_const (fun x hx => .inl (U.positive x hx).ne')).smul
    hf.continuousOn).aestronglyMeasurable U.D.isOpen.measurableSet

theorem square_bound (hf : Continuous f) (h : Control U β f C) :
    hSize U β (fun x => f x ^ 2) ≤ 3*(C*C) := by
  have he : U.weighted β (fun x => f x^2) = U.weighted β f * f := by
    funext x
    simp only [Spaces.Patch.weighted,smul_eq_mul,Pi.mul_apply,sq,mul_assoc]
  have hw := weighted_measurable U hf β
  have hm := hf.aestronglyMeasurable (μ := U.μ)
  have ht : eLpNorm f ⊤ U.μ ≤ C := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound h.sup
  have h₂ : eLpNorm (U.weighted β f * f) 2 U.μ ≤ C*C := by
    refine (Background.holder (p := 6) (q := 3) hw hm ?_).trans (mul_le_mul' h.six h.three)
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have h₄ : eLpNorm (fun x => f x^2) 4 U.μ ≤ C*C := by
    rw [show (fun x => f x^2) = f • f from funext fun _ => sq _]
    exact (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 4 f hm).trans (mul_le_mul' h.four ht)
  have h₆ : eLpNorm (U.weighted β f * f) 6 U.μ ≤ C*C := by
    exact (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 6 f hw).trans (mul_le_mul' h.six ht)
  rw [hSize,he]
  exact (add_le_add (add_le_add h₂ h₄) h₆).trans_eq (by ring)

end Curvature.Graph.Envelopes
