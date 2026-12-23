import Curvature.Coulomb.Window.Inclusions.GradientPaths
import Curvature.Recovery.LapseStep.Potential

/-!
# The energy equation with a potential

Step 1 of Lemma `st:classical-lapse:recovery-step`. On the homogeneous energy space the form
`∫ q Dw·Dz + ∫ V w z` is bounded linearly by the coefficient in `L^∞` and the potential in
`L^{3/2}`, and the functional `∫ V z` by the potential in `L^{6/5}`. The potential is nonnegative,
so the form is coercive with the constant of the flux. The solutions of a path of such equations
form a path of the same order by the theorem on parameter inverses.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Curvature.Coulomb Curvature.Coulomb.Window Curvature.Elliptic.WindowEnergy
open scoped Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.LapseStep

open Coulomb (Mat₃ fluxMap)
open Coulomb.Window (BoundedPath LebesguePath path_add path_linear)
open Elliptic (Test)
open Elliptic.DifferenceQuotient (matrixAction)
open Elliptic.QuotientEnergy (Equation)
open Elliptic.WindowEnergy (Bounds Coeff Dual Energy Lower dual_ext operator scalarPair
  scalarPair_apply test test_value valueL valueL_apply)
open Sobolev (classicalGradient)
open Weighted (X)

local notation "act" => Elliptic.QuotientEnergy.act
local notation "PathOn" => Connection.Buffer.Path

local instance dualGroup : NormedAddCommGroup Dual := inferInstance
local instance dualSemi : SeminormedAddCommGroup Dual := dualGroup.toSeminormedAddCommGroup
local instance dualNormed : NormedSpace ℝ Dual := inferInstance

/-! ### The form of a potential -/

/-- The form `∫ V w z` for a potential in `L^{3/2}`. -/
def potentialForm : Lp ℝ (3 / 2) (volume : Measure X) →L[ℝ] Energy →L[ℝ] Dual :=
  (ContinuousLinearMap.compL ℝ Energy (Lp ℝ 6 (volume : Measure X)) Dual).flip valueL ∘L
    ContinuousLinearMap.compL ℝ (Lp ℝ 6 (volume : Measure X)) Lower Dual scalarPair ∘L
      haveI : ENNReal.HolderTriple (3 / 2) 6 (6 / 5) :=
        ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
      (ContinuousLinearMap.mul ℝ ℝ).holderL volume (3 / 2) 6 (6 / 5)

theorem potentialForm_apply (V : Lp ℝ (3 / 2) (volume : Measure X)) (w z : Energy) :
    potentialForm V w z = ∫ x, V x * w.value x * z.value x := by
  haveI : ENNReal.HolderTriple (3 / 2) 6 (6 / 5) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  change scalarPair ((ContinuousLinearMap.mul ℝ ℝ).holder (6 / 5) V (valueL w)) z = _
  rw [scalarPair_apply]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 6 / 5) V (valueL w)] with x hx
  rw [hx, valueL_apply]
  rfl

/-- A coercive bounded form on the energy space gives a bijection onto the dual space. -/
theorem bijective_of_coercive {S : Energy →L[ℝ] Dual} {a : ℝ} (ha : 0 < a)
    (h : ∀ w, a * ‖w‖ ^ 2 ≤ S w w) : Function.Bijective S := by
  let B : Energy →ₗ[ℝ] Energy →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => S u v)
    (fun u w v => by rw [map_add, add_apply]) (fun c u v => by rw [map_smul, smul_apply])
    (fun u v w => map_add (S u) v w) (fun c u v => map_smul (S u) c v)
  obtain ⟨T, hT, -⟩ := Elliptic.coercive_isomorphism (M := ‖S‖) B
    (fun v w => S.le_opNorm₂ v w) ha h
  have he : (T : Energy → Dual) = S := funext fun u => ContinuousLinearMap.ext (hT u)
  rw [← he]
  exact T.bijective

/-! ### The classical equation in weak form -/

/-- A smooth lapse with `1 - n` represented by an energy class, solving
`div (q Dn) = V n` with the flux `q = √(det G) G⁻¹`. -/
structure LapseField (s₀ s₁ : ℝ) (G : ℝ → X → Mat₃) (V n : ℝ → X → ℝ) (u : ℝ → Energy) :
    Prop where
  smooth : ∀ t ∈ Icc s₀ s₁, ContDiff ℝ ∞ (n t)
  energy : ∀ t ∈ Icc s₀ s₁, ⇑(u t).value =ᵐ[volume] fun x => 1 - n t x
  equation : ∀ t ∈ Icc s₀ s₁, ∀ x, Elliptic.DifferenceQuotient.divergence
    (act (fun y => fluxMap (G t y)) (classicalGradient (n t))) x = V t x * n t x

/-- The gradient of an energy class with a smooth representative. -/
theorem gradient_of_smooth {e : Energy} {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ⇑e.value =ᵐ[volume] f) : ⇑e.gradient =ᵐ[volume] classicalGradient f := by
  have h₁ : Sobolev.HasWeakGradient ⊤ f e.gradient :=
    ⟨e.weak.1.congr (ae_restrict_of_ae he), fun j =>
      (e.weak.2 j).congr (ae_restrict_of_ae he) .rfl⟩
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have h₂ : Sobolev.HasWeakGradient ⊤ f (classicalGradient f) :=
    ⟨hf₁.continuous.locallyIntegrable.locallyIntegrableOn _, fun _ =>
      Sobolev.hasWeakDeriv_of_contDiffOn hf₁.contDiffOn _⟩
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using h₁.unique h₂

theorem gradient_one_sub {f : X → ℝ} (x : X) :
    classicalGradient (fun y => 1 - f y) x = -classicalGradient f x := by
  refine PiLp.ext fun i => ?_
  change fderiv ℝ (fun y => 1 - f y) x (Sobolev.axis i) = -fderiv ℝ f x (Sobolev.axis i)
  rw [fderiv_const_sub]
  rfl

namespace LapseField

variable {s₀ s₁ Λ t : ℝ} {l : ℕ∞} {G : ℝ → X → Mat₃} {V n : ℝ → X → ℝ} {u : ℝ → Energy}

theorem gradient_ae (h : LapseField s₀ s₁ G V n u) (ht : t ∈ Icc s₀ s₁) :
    ⇑(u t).gradient =ᵐ[volume] fun x => -classicalGradient (n t) x :=
  (gradient_of_smooth (contDiff_const.sub (h.smooth t ht)) (h.energy t ht)).trans
    (.of_forall gradient_one_sub)

/-- The classical equation holds against all compactly supported smooth functions. -/
theorem weak (h : LapseField s₀ s₁ G V n u) (hG : MetricArray s₀ s₁ Λ l G) (ht : t ∈ Icc s₀ s₁) :
    Equation (fun x => fluxMap (G t x)) (u t).gradient (fun x => V t x * n t x) 0 := by
  intro φ
  let P : X → X := act (fun y => fluxMap (G t y)) (classicalGradient (n t))
  have hP : ContDiff ℝ ∞ P := ((matrixAction 3).contDiff.comp (hG.flux_field ht)).clm_apply
    (Elliptic.DifferenceQuotient.gradient_smooth (h.smooth t ht))
  have h₁ : (∫ x, ⟪act (fun y => fluxMap (G t y)) (u t).gradient x, classicalGradient φ x⟫) =
      -∫ x, ⟪P x, classicalGradient φ x⟫ := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h.gradient_ae ht] with x hx
    change ⟪euclideanOperator (fluxMap (G t x)) ((u t).gradient x), _⟫ = _
    rw [hx, map_neg, inner_neg_left]
    rfl
  rw [h₁, ← Coulomb.Window.divergence_test hP φ]
  simp only [Pi.zero_apply, inner_zero_left, integral_zero, sub_zero]
  exact integral_congr_ae (.of_forall fun x => congrArg (· * φ x) (h.equation t ht x))

/-! ### The path of solutions -/

/-- **Step 1 of** `st:classical-lapse:recovery-step`. The energy classes of `1 - n` form a path of
the order of the coefficients. -/
theorem energy_path (h : LapseField s₀ s₁ G V n u) (hs : s₀ < s₁)
    (hG : MetricArray s₀ s₁ Λ l G) (hV : PotentialPath s₀ s₁ l V) : PathOn s₀ s₁ l u := by
  obtain ⟨Q, hQ, hq⟩ := (hG.flux_path hs.le 0).toMultiplier.lebesgue
  obtain ⟨W, hW, hw⟩ := hV.three_halves
  obtain ⟨Z, hZ, hz⟩ := hV.six_fifths
  let C : ℝ → Coeff := fun t => (matrixAction 3).compLpL ⊤ volume (Q t)
  have hC : PathOn s₀ s₁ l C := path_linear hQ _
  have hc (t : ℝ) (ht : t ∈ Icc s₀ s₁) :
      ⇑(C t) =ᵐ[volume] fun x => euclideanOperator (fluxMap (G t x)) := by
    filter_upwards [(matrixAction 3).coeFn_compLp (Q t), hq t ht] with x h₁ h₂
    rw [← h₂]
    exact h₁
  have hA : PathOn s₀ s₁ l fun t => operator (C t) + potentialForm (W t) :=
    path_add (path_linear (Y := Coeff) (Z := Energy →L[ℝ] Dual) hC operator)
      (path_linear (Z := Energy →L[ℝ] Dual) hW potentialForm)
  have hL : PathOn s₀ s₁ l fun t => scalarPair (Z t) := path_linear (Z := Dual) hZ scalarPair
  rw [Connection.Buffer.Path, if_neg hs.ne] at hA hL ⊢
  refine Hilbert.solution_path hA (fun t ht => ?_) hL fun t ht => ?_
  · have hb := hG.flux_bounds ht
    have he : hb.coefficient = C t := Lp.ext (hb.coefficient_ae.trans (hc t ht).symm)
    refine bijective_of_coercive hb.positive fun w => ?_
    have h₁ := hb.coercive w
    rw [he] at h₁
    have h₂ : 0 ≤ potentialForm (W t) w w := by
      rw [potentialForm_apply]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hw t ht] with x hx
      rw [hx, mul_assoc]
      exact mul_nonneg (hV.nonneg t ht x) (mul_self_nonneg _)
    exact h₁.trans (le_add_of_nonneg_right h₂)
  · refine dual_ext fun φ => ?_
    have hb := hG.flux_bounds ht
    have he : hb.coefficient = C t := Lp.ext (hb.coefficient_ae.trans (hc t ht).symm)
    have h₁ : operator (C t) (u t) (test φ) = ∫ x, V t x * n t x * φ x := by
      rw [← he, hb.operator_test]
      have h₂ := h.weak hG ht φ
      simp only [Pi.zero_apply, inner_zero_left, integral_zero, sub_zero] at h₂
      exact h₂
    have h₂ : potentialForm (W t) (u t) (test φ) = ∫ x, V t x * (1 - n t x) * φ x := by
      rw [potentialForm_apply]
      refine integral_congr_ae ?_
      filter_upwards [hw t ht, h.energy t ht, test_value φ] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    have h₃ : scalarPair (Z t) (test φ) = ∫ x, V t x * φ x := by
      rw [scalarPair_apply]
      refine integral_congr_ae ?_
      filter_upwards [hz t ht, test_value φ] with x h₁ h₂
      rw [h₁, h₂]
    have hi {f : X → ℝ} (hf : Continuous f) : Integrable fun x => f x * φ x :=
      (hf.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have hv := (hV.smooth t ht).continuous
    have hn := (h.smooth t ht).continuous
    have i₁ : Integrable fun x => V t x * n t x * φ x := hi (hv.mul hn)
    have i₂ : Integrable fun x => V t x * (1 - n t x) * φ x :=
      hi (hv.mul (continuous_const.sub hn))
    change operator (C t) (u t) (test φ) + potentialForm (W t) (u t) (test φ) = _
    rw [h₁, h₂, h₃, ← integral_add i₁ i₂]
    exact integral_congr_ae (.of_forall fun x => by ring)

end LapseField
end Curvature.Recovery.LapseStep
