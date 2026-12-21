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

/-- Restricting the joint open extension to a fixed angle leaves a
smooth ambient function, also at both time faces. -/
theorem smooth_phase_at {R : UnitSlab terminal} {u : Sphere → R.M → ℝ}
    (hu : SmoothScalar ((𝓡 2).prod A) (Function.uncurry u)) (θ : Sphere) :
    SmoothScalar A (u θ) := by
  intro p a hp
  obtain ⟨F,D,H⟩ := hu (θ,p) (θ,a)
    (by rw [extChartAt_prod]; exact ⟨mem_extChartAt_source θ,hp⟩)
  let J := fun y : E₄ => (extChartAt (𝓡 2) θ θ,y)
  have hc : ContDiff ℝ ∞ J := contDiff_const.prodMk contDiff_id
  have hm := H.mem
  rw [extChartAt_prod] at hm
  refine ⟨F ∘ J,J ⁻¹' D,H.isOpen.preimage hc.continuous,hm,
    H.smooth.comp hc.contDiffOn (mapsTo_preimage _ _),fun q hq hz => ?_⟩
  have he := H.agrees (θ,q)
  rw [extChartAt_prod] at he
  exact he ⟨mem_extChartAt_source θ,hq⟩ hz

theorem phase_setting {R : UnitSlab terminal} {u : Sphere → R.M → ℝ}
    (hu : SmoothScalar ((𝓡 2).prod A) (Function.uncurry u))
    (hr : ∀ θ p, Coarea.sliceGradient A R.g R.τ (u θ) p ≠ 0) (θ : Sphere) :
    Coarea.NullSetting (V := X) A R.g R.J R.τ R.Slice R.j (u θ) :=
  ⟨R.cartan.slab,R.slab.clock,smooth_phase_at hu θ,hr θ⟩

/-- One branch, with a single jointly smooth phase on the original slab.
Every section uses the complete original leaf. -/
structure UnitPhase (R : UnitSlab terminal) where
  u : Sphere → R.M → ℝ
  smooth_extension : SmoothScalar ((𝓡 2).prod A) (Function.uncurry u)
  regular : ∀ θ p, Coarea.sliceGradient A R.g R.τ (u θ) p ≠ 0
  time : ∀ θ p, (phase_setting (R := R) smooth_extension regular θ).Tu p =
    -((phase_setting (R := R) smooth_extension regular θ).b p)⁻¹
  chart : ∀ _ : Sphere, ∀ s : R.J, R.Slice s ≃ₘ^∞⟮S,S⟯ X
  chart_eq : ∀ θ s p, chart θ s p =
    u θ p.val • (θ : X) + angularGradient (fun w => u w p.val) θ

namespace UnitPhase

variable {R : UnitSlab terminal} (P : UnitPhase R)

theorem smooth : ContMDiff ((𝓡 2).prod A) 𝓘(ℝ,ℝ) ∞ (Function.uncurry P.u) :=
  Coarea.scalar_contMDiff P.smooth_extension

theorem setting (θ : Sphere) : Coarea.NullSetting (V := X) A R.g R.J R.τ R.Slice R.j (P.u θ) :=
  phase_setting P.smooth_extension P.regular θ

abbrev b (θ : Sphere) := (P.setting θ).b

def N (θ : Sphere) (p : R.M) : TangentSpace A p := -(P.setting θ).N p

def L (θ : Sphere) (p : R.M) : TangentSpace A p := R.T p + P.N θ p

theorem positive (θ : Sphere) (p : R.M) : 0 < P.b θ p := (P.setting θ).b_pos p

theorem unit (θ : Sphere) (p : R.M) : R.g p (P.N θ p) (P.N θ p) = 1 := by
  rw [N,map_neg (R.g p),neg_apply,map_neg,neg_neg,(P.setting θ).N_unit]

theorem normal (θ : Sphere) (p : R.M) : R.g p (R.T p) (P.N θ p) = 0 := by
  rw [N,map_neg,(P.setting θ).N_perp,neg_zero]

def sliceN (θ : Sphere) (s : R.J) (p : R.Slice s) : TangentSpace S p :=
  P.b θ p.val • gradient S (R.γ s) (P.u θ ∘ R.j s) p

theorem slice_gradient (θ : Sphere) (s : R.J) (p : R.Slice s) :
    gradient S (R.γ s) (P.u θ ∘ R.j s) p = (P.b θ p.val)⁻¹ • P.sliceN θ s p := by
  rw [sliceN,inv_smul_smul₀ (P.positive θ p.val).ne']

theorem push_sliceN (θ : Sphere) (s : R.J) (p : R.Slice s) :
    mfderiv S A (R.j s) p (P.sliceN θ s p) = P.N θ p.val := by
  rw [sliceN,map_smul,UnitSlab.γ,(P.setting θ).gradient_slice,N,Coarea.NullSetting.N,
    neg_smul,neg_neg]
  rfl

theorem sliceN_unit (θ : Sphere) (s : R.J) (p : R.Slice s) :
    R.γ s p (P.sliceN θ s p) (P.sliceN θ s p) = 1 := by
  rw [UnitSlab.γ,inducedField_apply,P.push_sliceN]
  exact P.unit θ p.val

theorem tangent (θ : Sphere) (s : R.J) (p : R.Slice s) :
    ∃ v, mfderiv S A (R.j s) p v = P.N θ p.val := ⟨_,P.push_sliceN θ s p⟩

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
