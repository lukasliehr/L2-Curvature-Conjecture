import Curvature.Aggregation.PrefixData.Optical
import Curvature.Aggregation.SignedPrefix.Wave
import Curvature.Strategy.Provisional.Rows

/-!
# The fields of the minus phase of a selected prefix

The notation of `st:fd147-3:notation` before any optical test. The increasing phase is `u = u_-`,
and `v_- = -u` has the level `-v` on the face `{u = v}`. Its first order data contain
`b,N,L,B,Π,χ,τ,k_P,k₁,d,ν₀,ζ,κ̄`, where all screen tensors are extended by `Π`. The scalars are
`c = □u`, `β = b-1`, `e_p = ηκ^p` and `f_p = χ₀τβ^p` with `κ = 1/64` and `β⁰ = 1`. The own and
section norms are suprema over given angles and all real levels.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Chart (Form)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

namespace Base

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- The phase `u = u_-`, which increases in time. -/
abbrev phase : SpherePhase X.T.slab := X.T.phase minus

/-- The scalar `c = □u`. -/
def wave (q : Event) (θ : Sphere) : ℝ := SlabCalculus.box X.T.slab (X.phase.phase θ) q

/-- The defect `β = b - 1`. -/
def defect (q : Event) (θ : Sphere) : ℝ := X.phase.b q θ - 1

/-- The sizes `e_p = ηκ^p` with `κ = 1/64`. -/
def e (r : ℕ) : ℝ := X.record.q.η * (1/64) ^ r

/-- The scalars `f_p = χ₀τβ^p`, with `β⁰ = 1`. -/
def f (r : ℕ) (q : Event) (θ : Sphere) : ℝ :=
  C.χ₀ q.2 * PhaseSlab.tau X.phase q θ * X.defect q θ ^ r

/-- The null frame of `u = u_-` at a point of the closed slab: `T = n⁻¹∂_t`, `b = |∇u|⁻¹`,
`N = -b∇u = b∇v_-`, `L = T+N`, `B = T-N`, and the slice projection `Π` to the screen. -/
theorem frame_fields {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    (X.phase.phase θ q = X.T.u minus (q.1,q.2,θ) ∧
      X.T.v minus q θ = -X.T.u minus (q.1,q.2,θ)) ∧
    X.T.slab.T q = ((X.T.slab.n q)⁻¹,0) ∧
    X.phase.b q θ = (X.T.slab.length q (X.T.slab.grad q (X.phase.phase θ)))⁻¹ ∧
    (X.phase.N q θ = (0,-(X.phase.b q θ • X.T.slab.grad q (X.phase.phase θ))) ∧
      X.phase.N q θ = (0,X.T.V minus q θ)) ∧
    X.phase.L q θ = X.T.slab.T q + X.phase.N q θ ∧
    X.phase.B q θ = X.T.slab.T q - X.phase.N q θ ∧
    ∀ Y : ℝ × Space, X.phase.proj q θ Y =
      (0,Y.2 - X.T.slab.slice q (X.T.V minus q θ) Y.2 • X.T.V minus q θ) := by
  have hv : X.T.v minus q θ = -X.T.u minus (q.1,q.2,θ) := neg_one_mul _
  refine ⟨⟨?_,hv⟩,rfl,congrArg Inv.inv (X.phase.rate_eq hq (mem_univ θ)),
    ⟨rfl,X.T.phase_N hq⟩,rfl,rfl,fun Y => X.T.phase_proj hq Y⟩
  change -X.T.v minus q θ = _
  rw [hv,neg_neg]

/-- The coefficients of `u = u_-` as forms on spacetime vectors, extended by `Π`. Here `D` is the
spacetime connection and `k` the second form of the slices. -/
theorem coefficient_fields (q : Event) (θ : Sphere) (Y Z : ℝ × Space) :
    let D := X.T.slab
    let N := (X.phase.N q θ).2
    let P := fun Y => X.phase.proj q θ Y
    let j := X.phase.jet q θ
    j.chi Y Z = D.metric q (D.cov q (fun p => X.phase.L p θ) (P Y)) (P Z) ∧
    PhaseSlab.tau X.phase q θ = trace (D.metric q) j.chi ∧
    PhaseSlab.chiHat X.phase q θ Y Z =
      j.chi Y Z - PhaseSlab.tau X.phase q θ / 2 * D.metric q (P Y) (P Z) ∧
    j.eta Y Z = j.k (P Y) (P Z) ∧
    j.kappa Y = j.k (X.phase.N q θ) (P Y) ∧
    (∀ v w : Space, j.k (0,v) (0,w) = D.k q v w) ∧
    j.d = D.k q N N - diff (Time.Domain.closedInterval X.T.pos) X.phase.logn q (0,N) ∧
    j.nu = D.k q N N + diff (Time.Domain.closedInterval X.T.pos) X.phase.logn q (0,N) ∧
    j.zeta Y = j.kappa Y +
      diff (Time.Domain.closedInterval X.T.pos) (fun p => Real.log (X.phase.b p θ)) q (P Y) ∧
    j.U Y = j.kappa Y -
      diff (Time.Domain.closedInterval X.T.pos) (fun p => Real.log (X.T.slab.n p)) q (P Y) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩

/-- `c = -b⁻¹τ` on the closed slab. In particular `f_p = -χ₀ b c β^p`. -/
theorem wave_eq {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    X.wave q θ = -((X.phase.b q θ)⁻¹ * PhaseSlab.tau X.phase q θ) ∧
      ∀ r, X.f r q θ = -(C.χ₀ q.2 * X.phase.b q θ * X.wave q θ * X.defect q θ ^ r) := by
  have h : X.wave q θ = -((X.phase.b q θ)⁻¹ * PhaseSlab.tau X.phase q θ) :=
    (wave_phase X.phase θ hq).2
  refine ⟨h,fun r => ?_⟩
  have hb := (X.phase.b_pos hq (mem_univ θ)).ne'
  rw [h,f]
  field_simp

/-- The first weight is `χ₀τ`. The sizes start with `η` and decrease by the factor `1/64`. -/
theorem weights_zero : (∀ q θ, X.f 0 q θ = C.χ₀ q.2 * PhaseSlab.tau X.phase q θ) ∧
    X.e 0 = X.record.q.η ∧ ∀ r, X.e (r+1) = X.e r / 64 := by
  refine ⟨fun q θ => ?_,?_,fun r => ?_⟩
  · rw [f,pow_zero,mul_one]
  · rw [e,pow_zero,mul_one]
  · rw [e,e,pow_succ]
    ring

end Base
end Curvature.Aggregation.PrefixData
