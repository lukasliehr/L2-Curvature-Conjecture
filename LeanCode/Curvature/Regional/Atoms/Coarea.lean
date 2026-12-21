import Curvature.Regional.Atoms.Pointwise

/-!
# A single contracted radial profile on the cut

Lemma `st:fd181-1:regional-atoms`. Coarea is applied to a Borel
nonnegative integrand extended by zero off the compact set. The test
bound is a separate bound at every level, including empty cuts.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional
open Cartan (ReferenceSlab PhaseFamily Coefficients)
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ} (P : PhaseFamily h C₀ ν)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Fin 4 → M → V) (γ : Γ) (w : Sphere) (q : ℝ → ℂ) {D : Set M}

variable [BorelSpace M] [SecondCountableTopology M]

def faceTest (D : Set M) (v : ℝ) :=
  eLpNorm (fun z : P.faceSet γ w v => nullContraction P B γ w z.val) 2
    ((P.faceMeasure γ w v).restrict (Subtype.val ⁻¹' D))

theorem contracted_face (hD : MeasurableSet D) {F : ℝ≥0∞}
    (hF : ∀ v, faceTest P B γ w D v ≤ F) (v : ℝ) :
    P.faceIntegral γ w (D.indicator (fun p => ‖contracted P B γ w q p‖ₑ ^ 2)) v ≤
      ENNReal.ofReal C₀ * ‖q v‖ₑ ^ 2 * F ^ 2 := by
  let c := ENNReal.ofReal C₀ * ‖q v‖ₑ ^ 2
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top enorm_ne_top)
  refine le_trans ?_ (mul_le_mul_right (pow_le_pow_left₀ zero_le (hF v) 2) c)
  rw [faceTest,two_square,← lintegral_indicator (hD.preimage measurable_subtype_coe),
    ← lintegral_const_mul' _ _ hc,Cartan.PhaseFamily.faceIntegral]
  refine lintegral_mono fun p => ?_
  by_cases hp : p.val ∈ D
  · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ Subtype.val ⁻¹' D from hp)]
    exact contracted_density P B γ w q p.property.2
  · rw [indicator_of_notMem hp,zero_mul]
    exact zero_le

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

omit [BorelSpace M] [SecondCountableTopology M] in
theorem contracted_measurable (hm : ∀ i, Measurable (D.indicator (B i))) (hq : Measurable q) :
    Measurable (D.indicator (fun p => ‖contracted P B γ w q p‖ₑ ^ 2)) := by
  have he : D.indicator (fun p => ‖contracted P B γ w q p‖ₑ ^ 2) =
      fun p => ‖∑ i, (P.atom γ w i q p).re • D.indicator (B i) p‖ₑ ^ 2 := by
    funext p
    by_cases hp : p ∈ D <;> simp [hp,contracted]
  rw [he]
  refine Measurable.pow_const (Measurable.enorm (Finset.measurable_sum _ fun i _ => ?_)) _
  exact (Complex.measurable_re.comp (P.atom_measurable γ w i hq)).smul (hm i)

variable [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)

theorem contracted_bound (hD : MeasurableSet D) (hm : ∀ i, Measurable (D.indicator (B i)))
    (hq : Measurable q) {F : ℝ≥0∞} (hF : ∀ v, faceTest P B γ w D v ≤ F) :
    eLpNorm (contracted P B γ w q) 2 ((h.spacetime e).restrict D) ≤
      ENNReal.ofReal (√C₀) * eLpNorm q 2 volume * F := by
  let f := D.indicator (fun p => ‖contracted P B γ w q p‖ₑ ^ 2)
  have hf : Measurable f := contracted_measurable P B γ w q hm hq
  have hc : MeasurableSet (t ⁻¹' P.cut γ) :=
    (P.cut_ord γ).measurableSet.preimage h.slab.clock.continuous.measurable
  have he : (∫⁻ p, f p ∂h.spacetime e) = ∫⁻ p in t ⁻¹' P.cut γ, f p ∂h.spacetime e := by
    rw [← lintegral_indicator hc]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ t ⁻¹' P.cut γ
    · exact (indicator_of_mem hp f).symm
    · have h₀ : t p ∉ interior (P.cut γ) := fun hh => hp (show t p ∈ P.cut γ from interior_subset hh)
      rw [indicator_of_notMem hp]
      by_cases hd : p ∈ D <;> simp [f,hd,contracted_zero P B γ w q h₀]
  apply le_of_square
  rw [two_square,← lintegral_indicator hD,he,(P.cut_coarea γ w e hf).2]
  have hw : Measurable (fun v => ENNReal.ofReal C₀ * ‖q v‖ₑ ^ 2) :=
    measurable_const.mul (hq.enorm.pow_const _)
  refine (lintegral_mono (contracted_face P B γ w q hD hF)).trans_eq ?_
  rw [lintegral_mul_const _ hw,lintegral_const_mul _ (hq.enorm.pow_const 2),mul_pow,mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg C₀),Real.sq_sqrt (zero_le_one.trans P.one_le),
    two_square]

end Curvature.Regional
