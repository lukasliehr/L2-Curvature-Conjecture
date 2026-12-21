import Curvature.Weighted.Elliptic.Solution.Products

/-!
# The scalar bilinear form and the forcing functional

For Lemma 16.23 use the gradient inner product of the actual
completion. The separate integrals are preserved when replacing
each of the L⁶ representatives by any equal class.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open Green (pair covectorLength)
open Hilbert
open Hilbert.ManifoldEnergy (covector tests)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {V f : M → ℝ}

theorem value_add (b z : A.Energy) :
    ⇑(b+z).value =ᵐ[A.μ] ⇑b.value + ⇑z.value := by
  rw [show (b+z).value = b.value + z.value from map_add (EnergySpace.valueL _) b z]
  exact Lp.coeFn_add _ _

theorem value_smul (t : ℝ) (b : A.Energy) :
    ⇑(t • b).value =ᵐ[A.μ] t • ⇑b.value := by
  rw [show (t • b).value = t • b.value from map_smul (EnergySpace.valueL _) t b]
  exact Lp.coeFn_smul _ _

def rhsLinear (hf : A.EnergySource f) : A.Energy →ₗ[ℝ] ℝ where
  toFun z := ∫ p, f p * z.value p ∂A.μ
  map_add' x y := by
    rw [← integral_add (A.forcing_integrable hf x) (A.forcing_integrable hf y)]
    refine integral_congr_ae ?_
    filter_upwards [A.value_add x y] with p hp
    rw [hp,Pi.add_apply,mul_add]
  map_smul' t z := by
    change _ = t * ∫ p, f p * z.value p ∂A.μ
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [A.value_smul t z] with p hp
    rw [hp,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem rhs_bound (hf : A.EnergySource f) (z : A.Energy) :
    ‖A.rhsLinear hf z‖ ≤ A.Hg * A.sourceSize f * ‖z‖ := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs]
  exact (A.forcing_bound hf z).2

def rhs (hf : A.EnergySource f) : StrongDual ℝ A.Energy :=
  (A.rhsLinear hf).mkContinuous (A.Hg * A.sourceSize f) (A.rhs_bound hf)

theorem rhs_apply (hf : A.EnergySource f) (z : A.Energy) :
    A.rhs hf z = ∫ p, f p * z.value p ∂A.μ := rfl

theorem rhs_norm (hf : A.EnergySource f) : ‖A.rhs hf‖ ≤ A.Hg * A.sourceSize f :=
  (A.rhs hf).opNorm_le_bound
    (mul_nonneg (zero_le_one.trans A.Hg_one) (A.sourceSize_nonneg _)) (A.rhs_bound hf)

def interaction (V : M → ℝ) (b z : A.Energy) :=
  ∫ p, V p * b.value p * z.value p ∂A.μ

theorem interaction_comm (V : M → ℝ) (b z : A.Energy) :
    A.interaction V b z = A.interaction V z b :=
  integral_congr_ae (.of_forall fun _ => mul_right_comm _ _ _)

theorem interaction_add (hV : A.EnergySource V) (b x y : A.Energy) :
    A.interaction V b (x+y) = A.interaction V b x + A.interaction V b y := by
  unfold interaction
  rw [← integral_add (A.interaction_bound hV b x).1 (A.interaction_bound hV b y).1]
  refine integral_congr_ae ?_
  filter_upwards [A.value_add x y] with p hp
  rw [hp,Pi.add_apply,mul_add]

theorem interaction_smul (V : M → ℝ) (t : ℝ) (b z : A.Energy) :
    A.interaction V b (t • z) = t * A.interaction V b z := by
  unfold interaction
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [A.value_smul t z] with p hp
  rw [hp,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def bilinear (hV : A.EnergySource V) : A.Energy →ₗ[ℝ] A.Energy →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun b z => ⟪b,z⟫ + A.interaction V b z) ?_ ?_ ?_ ?_
  · intro x y z
    rw [inner_add_left,A.interaction_comm V (x+y),A.interaction_add hV,
      A.interaction_comm V z x,A.interaction_comm V z y]
    ring
  · intro t x z
    rw [real_inner_smul_left,A.interaction_comm V (t • x),A.interaction_smul,
      A.interaction_comm V z x,smul_eq_mul,mul_add]
  · intro b x y
    rw [inner_add_right,A.interaction_add hV]
    ring
  · intro t b z
    rw [real_inner_smul_right,A.interaction_smul,smul_eq_mul,mul_add]

theorem bilinear_bound (hV : A.EnergySource V) (b z : A.Energy) :
    |A.bilinear hV b z| ≤ (1 + A.potentialCost V) * ‖b‖ * ‖z‖ := by
  have hb : |A.interaction V b z| ≤ A.potentialCost V * ‖b‖ * ‖z‖ := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    simp only [Real.norm_eq_abs]
    exact (A.interaction_bound hV b z).2
  exact (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm b z) hb).trans_eq
    (by ring))

def form (hV : A.EnergySource V) : A.Energy →L[ℝ] StrongDual ℝ A.Energy :=
  formOperator (A.bilinear hV) (A.bilinear_bound hV)

theorem form_apply (hV : A.EnergySource V) (b z : A.Energy) :
    A.form hV b z = (∫ p, pair g (covector b) (covector z) p ∂A.μ) +
      (∫ p, V p * b.value p * z.value p ∂A.μ) := by
  rw [← Green.Energy.pair_integral]
  rfl

theorem coercive (hV : A.EnergySource V) (hv : ∀ᵐ p ∂A.μ, 0 ≤ V p) (b : A.Energy) :
    1 * ‖b‖^2 ≤ A.bilinear hV b b := by
  change _ ≤ ⟪b,b⟫ + A.interaction V b b
  rw [one_mul,real_inner_self_eq_norm_sq]
  apply le_add_of_nonneg_right
  apply integral_nonneg_of_ae
  filter_upwards [hv] with p hp
  rw [mul_assoc,← sq]
  exact mul_nonneg hp (sq_nonneg _)

theorem solution_iff (hV : A.EnergySource V) (hv : ∀ᵐ p ∂A.μ, 0 ≤ V p)
    (hf : A.EnergySource f) (b : A.Energy) :
    A.EnergySolution V f b ↔ A.form hV b = A.rhs hf := by
  constructor
  · intro hb
    ext z
    rw [A.form_apply,A.rhs_apply,hb.equation]
  · intro he
    refine ⟨hV,hv,hf,fun z => (differential_bound b z).1,fun z => (A.interaction_bound hV b z).1,
      A.forcing_integrable hf,fun z => ?_⟩
    rw [← A.form_apply hV,he,A.rhs_apply]

theorem energy_intro (hV : A.Potential V) (hf : A.EnergySource f) (b : A.Energy)
    (he : ∀ t : tests M, let z := Green.Energy.test A.sobolev t
      (∫ p, pair g (covector b) (covector z) p ∂A.μ) +
      (∫ p, V p * b.value p * z.value p ∂A.μ) = ∫ p, f p * z.value p ∂A.μ) :
    A.EnergySolution V f b := by
  apply (A.solution_iff hV.weighted (.of_forall hV.nonneg) hf b).mpr
  apply ContinuousLinearMap.ext
  exact congrFun ((Green.Energy.test_dense A.sobolev).equalizer
    (A.form hV.weighted b).continuous (A.rhs hf).continuous (funext fun t => by
      simp only [Function.comp_apply,A.form_apply,A.rhs_apply]
      exact he t))

end Curvature.Weighted.Elliptic.AtlasData
