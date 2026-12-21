import Curvature.Registration.ReferenceSlab.Basic
import Curvature.Measure.Coarea.Polar.Metric
import Curvature.Measure.Coarea.NullMeasures
import Curvature.Tensor.Insert

/-!
# Full phases of a unit reference slab

Use the section metric and area of the full temporal coarea setting.
The derivative along the future normal is negative here. Consequently
the spatial direction is the negative of the one used for the opposite
optical sign in the general coarea formulas.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Angular (Sphere tangentIncl)
open Coarea (Sheet)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

def angularGradient (f : Sphere → ℝ) (θ : Sphere) : X :=
  tangentIncl θ (gradient (𝓡 2) Coarea.Polar.roundMetric f θ)

theorem angularGradient_perp (f : Sphere → ℝ) (θ : Sphere) :
    ⟪(θ : X),angularGradient f θ⟫ = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← Angular.tangentIncl_range]
  exact ⟨_,rfl⟩

variable {terminal : Bool}

/-- One branch, with a single jointly smooth phase on the original slab.
Every section uses the complete original leaf. -/
structure UnitPhase (R : UnitSlab terminal) where
  u : Sphere → R.M → ℝ
  smooth : ContMDiff ((𝓡 2).prod A) 𝓘(ℝ,ℝ) ∞ (Function.uncurry u)
  setting : ∀ θ, Coarea.NullSetting (V := X) A R.g R.J R.τ R.Slice R.j (u θ)
  time : ∀ θ p, (setting θ).Tu p = -((setting θ).b p)⁻¹
  chart : ∀ _ : Sphere, ∀ s : R.J, R.Slice s ≃ₘ^∞⟮S,S⟯ X
  chart_eq : ∀ θ s p, chart θ s p =
    u θ p.val • (θ : X) + angularGradient (fun w => u w p.val) θ

namespace UnitPhase

variable {R : UnitSlab terminal} (P : UnitPhase R)

abbrev b (θ : Sphere) := (P.setting θ).b

def N (θ : Sphere) (p : R.M) : TangentSpace A p := -(P.setting θ).N p

def L (θ : Sphere) (p : R.M) : TangentSpace A p := R.T p + P.N θ p

theorem positive (θ : Sphere) (p : R.M) : 0 < P.b θ p := (P.setting θ).b_pos p

theorem unit (θ : Sphere) (p : R.M) : R.g p (P.N θ p) (P.N θ p) = 1 := by
  rw [N,map_neg (R.g p),neg_apply,map_neg,neg_neg,(P.setting θ).N_unit]

theorem normal (θ : Sphere) (p : R.M) : R.g p (R.T p) (P.N θ p) = 0 := by
  rw [N,map_neg,(P.setting θ).N_perp,neg_zero]

theorem tangent (θ : Sphere) (s : R.J) (p : R.Slice s) :
    ∃ v, mfderiv S A (R.j s) p v = P.N θ p.val := by
  change P.N θ p.val ∈ LinearMap.range (mfderiv S A (R.j s) p).toLinearMap
  rw [R.slab.tangent]
  change mvfderiv A R.τ p.val _ = 0
  rw [N,map_neg,(P.setting θ).N_tangent,neg_zero]

theorem null (θ : Sphere) (p : R.M) : R.g p (P.L θ p) (P.L θ p) = 0 := by
  have ht : R.g p (R.T p) (R.T p) = -1 := R.slab.slab.unit p
  simp [L,map_add,add_apply,P.unit,P.normal,R.C.metric.symm p (P.N θ p) (R.T p),ht]

theorem normalized (θ : Sphere) (p : R.M) : R.g p (P.L θ p) (R.T p) = -1 := by
  rw [L,map_add,add_apply,R.C.metric.symm p (P.N θ p),P.normal,add_zero]
  exact R.slab.slab.unit p

theorem gradient_eq (θ : Sphere) (p : R.M) :
    gradient A R.g (P.u θ) p = (P.b θ p)⁻¹ • P.L θ p := by
  rw [(P.setting θ).gradient_u,P.time,neg_neg,L,smul_add,N,Coarea.NullSetting.N,neg_smul,
    neg_neg,inv_smul_smul₀ (P.positive θ p).ne']

theorem differential (θ : Sphere) (p : R.M) (v : TangentSpace A p) :
    mvfderiv A (P.u θ) p v = (P.b θ p)⁻¹ * R.g p (P.L θ p) v := by
  rw [← R.C.metric.gradient_pairing,P.gradient_eq,map_smul,smul_apply,smul_eq_mul]

theorem chart_value (θ : Sphere) (s : R.J) (p : R.Slice s) :
    ⟪(θ : X),P.chart θ s p⟫ = P.u θ p.val := by
  rw [P.chart_eq,inner_add_right,angularGradient_perp,add_zero,real_inner_smul_right,
    real_inner_self_eq_norm_sq,show ‖(θ : X)‖ = 1 from norm_eq_of_mem_sphere θ,one_pow,mul_one]

def angularN (θ : Sphere) (p : R.M) (v : TangentSpace (𝓡 2) θ) : TangentSpace A p :=
  let f : Sphere → E₄ := fun w => P.N w p
  show E₄ from mfderiv (𝓡 2) 𝓘(ℝ,E₄) f θ v

/-- An intrinsic operator norm test for the angular Gram error. -/
def gramBound (C η : ℝ) : Prop :=
  ∀ θ p, ∀ v w : TangentSpace (𝓡 2) θ,
    |R.g p (P.angularN θ p v) (P.angularN θ p w) - ⟪tangentIncl θ v,tangentIncl θ w⟫| ≤
      C * η * ‖tangentIncl θ v‖ * ‖tangentIncl θ w‖

structure Bounds (C η : ℝ) : Prop where
  metric : ∀ θ s x, ∀ v : X, C⁻¹ * ‖v‖^2 ≤
    inducedField S S (P.chart θ s).symm (R.γ s) x v v ∧
    inducedField S S (P.chart θ s).symm (R.γ s) x v v ≤ C * ‖v‖^2
  lapse : ∀ θ p, |P.b θ p - 1| + ‖angularGradient (fun w => P.b w p) θ‖ ≤ C * η
  gram : P.gramBound C η

structure Smooth : Prop where
  b : ContMDiff ((𝓡 2).prod A) 𝓘(ℝ,ℝ) ∞ (Function.uncurry P.b)
  N : ContMDiff ((𝓡 2).prod A) (A).tangent ∞ (fun z : Sphere × R.M =>
    Bundle.TotalSpace.mk' E₄ z.2 (P.N z.1 z.2))

local instance leafCountable (R : UnitSlab terminal) (s : R.J) :
    SecondCountableTopology (R.Slice s) := Topology.IsEmbedding.subtypeVal.secondCountableTopology

abbrev face (θ : Sphere) (v : ℝ) := Sheet (P.u θ) v

def μL (θ : Sphere) (v : ℝ) : Measure (P.face θ v) := (P.setting θ).nuL v

def fluxLength (θ : Sphere) (p : R.M) : ℝ :=
  R.C.metric.observerNorm (normal_unit (R.C.timelike p))
    (Tensor.insert 0 (P.L θ p) (R.C.metric.jetTensor 0 p))

def flux : ℝ≥0∞ :=
  ⨆ θ, ⨆ v, eLpNorm (fun p : P.face θ v => P.fluxLength θ p.val) 2 (P.μL θ v)

end UnitPhase
end Curvature.Registration
