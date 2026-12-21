import Curvature.Weighted.Elliptic.Critical.Estimate

/-!
# Actual scalar inverse at the central weight

Theorem 16.25 (`sc:weighted-elliptic:scalar-critical`). The
continuous linear bijection and its inverse use the original
atlas spaces. The inverse represents the unique energy solution
for every source. Its quantitative estimate works with any
permitted radius and any valid uniform recovery bound.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f u : M → ℝ} (hV : A.Potential V)
    {R : ℝ} {C : ℝ≥0∞} {b : A.Energy}

set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem energy_mem (hf : A.EnergySource f) :
    A.MemScalar 2 (-1/2) (A.energyInverse hV hf).value := by
  obtain ⟨R,hR,ha⟩ := A.radius_exists hV
  obtain ⟨C,hC⟩ := A.recovery_exists hV hR
  exact (A.recovered hV hR ha hC (A.energyInverse_spec hV hf)).1

theorem J_surjective : Function.Surjective (A.J hV) := by
  intro y
  have hf := A.source_repr y
  obtain ⟨x,hx⟩ := (A.exists_repr hg le_rfl).mp (A.energy_mem hV hf)
  refine ⟨x,A.space_ext ((A.J_repr_of_ae hV x hx).trans ?_)⟩
  exact ((A.energyInverse_spec hV hf).operator_eq hV).symm

theorem J_bijective : Function.Bijective (A.J hV) :=
  ⟨A.J_injective hV,A.J_surjective hV⟩

def centralLinear (hV : A.Potential V) : A.Space 2 (-1/2) ≃ₗ[ℝ] A.Space 0 (-5/2) :=
  LinearEquiv.ofBijective (A.J hV).toLinearMap (A.J_bijective hV)

theorem preimage_bound (hR : A.R₀ ≤ R) (ha : 7*A.error V R ≤ 1/2)
    (hC : A.RecoveryBound V R C) (y : A.Space 0 (-5/2)) :
    ‖(A.centralLinear hV).symm y‖ ≤
      A.inverseCost A.Λ R C * (1+A.Hg+A.Sg*A.Hg) * A.sourceSize (A.repr y) := by
  have he : A.J hV ((A.centralLinear hV).symm y) = y := (A.centralLinear hV).apply_symm_apply y
  have hb := (A.recovered hV hR ha hC (A.energyInverse_spec hV (A.source_repr y))).2
  rw [← A.norm_eq_of_ae hg _ (A.J_value hV he).symm,toReal_enorm] at hb
  exact hb

theorem preimage_continuous : ∃ K : ℝ, ∀ y : A.Space 0 (-5/2),
    ‖(A.centralLinear hV).symm y‖ ≤ K * ‖y‖ := by
  obtain ⟨R,hR,ha⟩ := A.radius_exists hV
  obtain ⟨C,hC⟩ := A.recovery_exists hV hR
  let K := A.inverseCost A.Λ R C * (1+A.Hg+A.Sg*A.Hg)
  have hc := zero_lt_one.trans_le (A.inverseCost_one A.Λ R C)
  have hs := A.Sg_pos
  have hh := zero_lt_one.trans_le A.Hg_one
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K * (A.sourceCost A.Λ (-5/2)).toReal,fun y => ?_⟩
  rw [mul_assoc]
  exact (A.preimage_bound hV hR ha hC y).trans
    (mul_le_mul_of_nonneg_left (A.source_bound_repr y) hk)

def inverse (hV : A.Potential V) : A.Space 0 (-5/2) →L[ℝ] A.Space 2 (-1/2) :=
  (A.centralLinear hV).symm.toLinearMap.mkContinuous
    (A.preimage_continuous hV).choose (A.preimage_continuous hV).choose_spec

theorem J_inverse (y : A.Space 0 (-5/2)) : A.J hV (A.inverse hV y) = y :=
  (A.centralLinear hV).apply_symm_apply y

theorem inverse_J (x : A.Space 2 (-1/2)) : A.inverse hV (A.J hV x) = x :=
  (A.centralLinear hV).symm_apply_apply x

theorem inverse_value (y : A.Space 0 (-5/2)) :
    A.repr (A.inverse hV y) =ᵐ[A.μ] ⇑(A.energyInverse hV (A.source_repr y)).value :=
  (A.J_value hV (A.J_inverse hV y)).symm

theorem inverse_bound (hR : A.R₀ ≤ R) (ha : 7*A.error V R ≤ 1/2)
    (hC : A.RecoveryBound V R C) (y : A.Space 0 (-5/2)) :
    ‖A.inverse hV y‖ ≤ A.inverseCost A.Λ R C * (1+A.Hg+A.Sg*A.Hg) * A.sourceSize (A.repr y) :=
  A.preimage_bound hV hR ha hC y

theorem inverse_energy (y : A.Space 0 (-5/2)) :
    ∃! b : A.Energy, A.EnergySolution V (A.repr y) b ∧
      A.repr (A.inverse hV y) =ᵐ[A.μ] b.value := by
  refine ⟨A.energyInverse hV (A.source_repr y),⟨A.energyInverse_spec hV (A.source_repr y),
    A.inverse_value hV y⟩,fun b hb => ?_⟩
  exact A.solve_unique hV.weighted (.of_forall hV.nonneg) (A.source_repr y) hb.1

theorem scalar_critical :
    Function.Bijective (A.J hV) ∧ ∃ R C, A.R₀ ≤ R ∧ 7*A.error V R ≤ 1/2 ∧
      A.RecoveryBound V R C ∧ 1 ≤ A.inverseCost A.Λ R C ∧
      ∀ y : A.Space 0 (-5/2), A.J hV (A.inverse hV y) = y ∧
        A.EnergySolution V (A.repr y) (A.energyInverse hV (A.source_repr y)) ∧
        A.repr (A.inverse hV y) =ᵐ[A.μ] ⇑(A.energyInverse hV (A.source_repr y)).value ∧
        ‖A.inverse hV y‖ ≤ A.inverseCost A.Λ R C * (1+A.Hg+A.Sg*A.Hg) *
          A.sourceSize (A.repr y) := by
  obtain ⟨R,hR,ha⟩ := A.radius_exists hV
  obtain ⟨C,hC⟩ := A.recovery_exists hV hR
  exact ⟨A.J_bijective hV,R,C,hR,ha,hC,A.inverseCost_one _ _ _,fun y =>
    ⟨A.J_inverse hV y,A.energyInverse_spec hV (A.source_repr y),
      A.inverse_value hV y,A.inverse_bound hV hR ha hC y⟩⟩

end AtlasData
end Curvature.Weighted.Elliptic
