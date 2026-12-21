import Curvature.Elliptic.WindowEnergy.Coefficient

/-!
# Coercive solution for an energy source

Lemma `st:fd007-1:window-energy`. The functional depends on P and z
alone. A scalar source r representing it on compact tests yields the
same solution. Equality of bounded functionals on the test gradients
implies equality on the completed energy space.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.WindowEnergy
open Sobolev QuotientEnergy

variable {q : Field Mat} {a b : ℝ} {P : Field Point} {z r : Field ℝ}

/-- The pair of source classes with its sum norm. -/
def data (hP : MemLp P 2 volume) (hz : MemLp z (6/5) volume) : Source :=
  WithLp.toLp 1 (hP.toLp P,hz.toLp z)

theorem data_norm (hP : MemLp P 2 volume) (hz : MemLp z (6/5) volume) :
    ‖data hP hz‖ = (eLpNorm P 2 volume).toReal + (eLpNorm z (6/5) volume).toReal := by
  rw [WithLp.prod_norm_eq_of_L1]
  exact congrArg₂ (· + ·) (Lp.norm_toLp P hP) (Lp.norm_toLp z hz)

theorem functional_integrable (hP : MemLp P 2 volume) (hz : MemLp z (6/5) volume)
    (v : Energy) :
    Integrable (fun x => ⟪P x,v.gradient x⟫) ∧ Integrable (fun x => z x * v.value x) :=
  ⟨pair_integrable hP (Lp.memLp _),hz.integrable_mul (Lp.memLp _)⟩

theorem functional_data (hP : MemLp P 2 volume) (hz : MemLp z (6/5) volume) (v : Energy) :
    functional (data hP hz) v = -(∫ x, ⟪P x,v.gradient x⟫) - ∫ x, z x * v.value x := by
  rw [functional_apply]
  congr 1
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with x hx using congrArg (fun u => ⟪u,_⟫) hx
  · apply integral_congr_ae
    filter_upwards [hz.coeFn_toLp] with x hx using congrArg (· * _) hx

def test (φ : Test ⊤) : Energy := Homogeneous.equivalence ℝ ℝ (Homogeneous.ι ℝ φ)

theorem test_gradient (φ : Test ⊤) :
    ⇑(test φ).gradient =ᵐ[volume] classicalGradient φ := by
  change ⇑((Homogeneous.equivalence ℝ ℝ).symm (test φ)).val =ᵐ[volume] _
  rw [test,LinearIsometryEquiv.symm_apply_apply]
  exact Homogeneous.testGradient_ae ℝ φ

theorem test_value (φ : Test ⊤) : ⇑(test φ).value =ᵐ[volume] φ := by
  rw [test,Homogeneous.DotH1.value_equivalence,Homogeneous.J_ι]
  exact Homogeneous.testValue_ae ℝ φ

theorem dual_ext {L K : Dual} (h : ∀ φ : Test ⊤, L (test φ) = K (test φ)) : L = K := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (Homogeneous.equivalence ℝ ℝ).surjective v
  have hc := (Homogeneous.equivalence ℝ ℝ).continuous
  exact (Homogeneous.ι_dense ℝ).induction_on w
    (isClosed_eq (L.continuous.comp hc) (K.continuous.comp hc)) h

theorem functional_test (hP : MemLp P 2 volume) (hz : MemLp z (6/5) volume) (φ : Test ⊤) :
    functional (data hP hz) (test φ) =
      -(∫ x, ⟪P x,classicalGradient φ x⟫) - ∫ x, z x * φ x := by
  rw [functional_data]
  congr 1
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [test_gradient φ] with x hx using congrArg (fun u => ⟪_,u⟫) hx
  · apply integral_congr_ae
    filter_upwards [test_value φ] with x hx using congrArg (_ * ·) hx

theorem Bounds.operator_test (h : Bounds q a b) (u : Energy) (φ : Test ⊤) :
    operator h.coefficient u (test φ) =
      ∫ x, ⟪QuotientEnergy.act q u.gradient x, classicalGradient φ x⟫ := by
  rw [h.operator_apply]
  apply integral_congr_ae
  filter_upwards [test_gradient φ] with x hx using congrArg (fun z => ⟪_,z⟫) hx

theorem Bounds.solve_pair (h : Bounds q a b) (hP : MemLp P 2 volume)
    (hz : MemLp z (6/5) volume) :
    ∃! u : Energy, ∀ φ : Test ⊤,
      (∫ x, ⟪QuotientEnergy.act q u.gradient x, classicalGradient φ x⟫) =
        -(∫ x, ⟪P x,classicalGradient φ x⟫) - ∫ x, z x * φ x := by
  obtain ⟨S,hS,_⟩ := h.isomorphism
  have he (u : Energy) (φ : Test ⊤) : S u (test φ) =
      ∫ x, ⟪QuotientEnergy.act q u.gradient x,classicalGradient φ x⟫ := by
    change S.toContinuousLinearMap u (test φ) = _
    rw [hS,h.operator_test]
  refine ⟨S.symm (functional (data hP hz)),fun φ => ?_,fun v hv => ?_⟩
  · rw [← he,S.apply_symm_apply,functional_test hP hz]
  · apply S.injective
    rw [S.apply_symm_apply]
    exact dual_ext fun φ => (he v φ).trans ((hv φ).trans (functional_test hP hz φ).symm)

/-- In particular, a pure divergence source gives the vector-flux
form of the equation used in the global gradient estimates. -/
theorem Bounds.solve_vector (h : Bounds q a b) (hP : MemLp P 2 volume) :
    ∃ u : Energy, Equation q u.gradient 0 P := by
  obtain ⟨u,hu,_⟩ := h.solve_pair hP (MemLp.zero (p := 6/5) (μ := volume) (ε := ℝ))
  exact ⟨u,fun φ => by simpa using hu φ⟩

/-- The inverse, its operator norm and uniqueness in real compact tests
for the prescribed scalar source. The operator and functional themselves
are defined on the full spaces of classes in `WindowEnergy.Forms`. -/
theorem window_energy (h : Bounds q a b) (hP : MemLp P 2 volume)
    (hz : MemLp z (6/5) volume) (hr : MemLp r 2 volume)
    (he : ∀ φ : Test ⊤, (∫ x, r x * φ x) =
      -(∫ x, ⟪P x,classicalGradient φ x⟫) - ∫ x, z x * φ x) :
    ∃ S : Energy ≃L[ℝ] Dual, S.toContinuousLinearMap = operator h.coefficient ∧
      ‖S.symm.toContinuousLinearMap‖ ≤ a⁻¹ ∧
      (∀ φ : Test ⊤, Integrable (fun x => r x * φ x)) ∧
      ∀ u : Energy, (∀ φ : Test ⊤, (∫ x, ⟪QuotientEnergy.act q u.gradient x,classicalGradient φ x⟫) =
        ∫ x, r x * φ x) ↔ u = S.symm (functional (data hP hz)) := by
  obtain ⟨S,hS,hb⟩ := h.isomorphism
  refine ⟨S,hS,hb,fun φ => ?_,fun u => ?_⟩
  · exact hr.integrable_mul (p := 2) (q := 2)
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
  · rw [← S.injective.eq_iff (a := u), S.apply_symm_apply]
    change _ ↔ S.toContinuousLinearMap u = _
    rw [hS]
    constructor
    · intro hu
      exact dual_ext fun φ => (h.operator_test u φ).trans
        ((hu φ).trans ((he φ).trans (functional_test hP hz φ).symm))
    · intro hu φ
      rw [← h.operator_test,hu,functional_test hP hz,he]

end Curvature.Elliptic.WindowEnergy
