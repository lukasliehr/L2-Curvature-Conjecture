import Curvature.Strategy.RowAgreement.Rows
import Curvature.Strategy.Provisional.Ordinary.OrdinaryBounds

/-!
# The curvature and the ray fields on a common prefix

For `st:fd152-4:prefix-inputs`. Two transported data with the same lapse, metric and phases on
`[0,r]` have the same null components of the curvature there, and the same `d_Pτ`, `μ` and `Bb`.
The component `ς` also depends on the orientation of the fibres.
-/

open Module Set Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Strategy.RowAgreement

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.AngularGeometry.PositivePhase
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (joint_tau)
open Provisional

section Slab
variable {I J J' : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {D' : NormalSlab J' E M} {O : Set A}
    {P : PositivePhase D G O} {P' : PositivePhase D' G O} {p : ℝ × M} {θ : A}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem SlabAgree.flat_eq (h : SlabAgree I D D') (hp : p.1 ∈ I.carrier) :
    D.flat p = D'.flat p := by
  unfold NormalSlab.flat
  rw [h.metric_eq hp]

theorem SlabAgree.curv_eq (h : SlabAgree I D D') (hp : p.1 ∈ I.carrier) :
    D.curv p = D'.curv p := by
  unfold NormalSlab.curv NormalSlab.riem
  rw [h.metric_eq hp,h.Rop_eq hp]

namespace PhaseAgree
variable (h : PhaseAgree I P P') (hp : p.1 ∈ I.carrier) (hθ : θ ∈ O)
include h hp hθ

theorem alpha_eq : P.alpha p θ = P'.alpha p θ := by
  rw [PositivePhase.alpha,PositivePhase.alpha,h.metric_eq hp,h.Rop_eq hp,h.L_eq hp hθ,
    h.proj_eq hp hθ]

theorem beta_eq : P.beta p θ = P'.beta p θ := by
  rw [PositivePhase.beta,PositivePhase.beta,h.metric_eq hp,h.Rop_eq hp,h.L_eq hp hθ,
    h.B_eq hp hθ,h.proj_eq hp hθ]

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem rho_eq : P.rho p θ = P'.rho p θ := by
  rw [PositivePhase.rho,PositivePhase.rho,h.four_eq hp,h.L_eq hp hθ,h.B_eq hp hθ]

theorem betaBar_eq : Dispersive.Rays.betaBar P p θ = Dispersive.Rays.betaBar P' p θ := by
  rw [Dispersive.Rays.betaBar,Dispersive.Rays.betaBar,h.metric_eq hp,h.Rop_eq hp,h.L_eq hp hθ,
    h.B_eq hp hθ,h.proj_eq hp hθ]

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem sigma_eq {o : D.Oriented} {o' : D'.Oriented} (ho : o.fibre p = o'.fibre p) :
    P.sigma o p θ = P'.sigma o' p θ := by
  rw [PositivePhase.sigma,PositivePhase.sigma,h.flat_eq hp,h.curv_eq hp,h.L_eq hp hθ,
    h.B_eq hp hθ,ho]

/-- The differential of the trace. -/
theorem diff_tau_eq : (diff J (fun q => PhaseSlab.tau P q θ) p : ℝ × E →L[ℝ] ℝ) =
    diff J' (fun q => PhaseSlab.tau P' q θ) p :=
  h.diff_eq (((joint_tau P).comp (chart_mem_maximalAtlas θ) (preferred_angle hθ)).regular
      (preferred_angle hθ))
    (((joint_tau P').comp (chart_mem_maximalAtlas θ) (preferred_angle hθ)).regular
      (preferred_angle hθ)) (fun t ht x => h.tau_eq (p := (t,x)) ht hθ) hp

theorem dTau_eq : Dispersive.Rays.dTau P p θ = Dispersive.Rays.dTau P' p θ := by
  rw [Dispersive.Rays.dTau,Dispersive.Rays.dTau,PositivePhase.gradP,PositivePhase.gradP,
    h.diff_tau_eq hp hθ,h.proj_eq hp hθ]

theorem mu_eq : Dispersive.Rays.mu P p θ = Dispersive.Rays.mu P' p θ := by
  rw [Dispersive.Rays.mu,Dispersive.Rays.mu,h.diff_tau_eq hp hθ,h.B_eq hp hθ,h.jet_eq hp hθ,
    h.tau_eq hp hθ]

theorem Bb_eq : Dispersive.Rays.Bb P p θ = Dispersive.Rays.Bb P' p θ := by
  have hd : (diff J (fun q => P.b q θ) p : ℝ × E →L[ℝ] ℝ) = diff J' (fun q => P'.b q θ) p :=
    h.diff_eq (((PhaseSlab.joint_b (P := P)).comp (chart_mem_maximalAtlas θ)
        (preferred_angle hθ)).regular (preferred_angle hθ))
      (((PhaseSlab.joint_b (P := P')).comp (chart_mem_maximalAtlas θ) (preferred_angle hθ)).regular
        (preferred_angle hθ)) (fun t ht x => h.b_eq (p := (t,x)) ht hθ) hp
  rw [Dispersive.Rays.Bb,Dispersive.Rays.Bb,hd,h.B_eq hp hθ]

end PhaseAgree
end Slab

namespace PrefixAgree
variable {S S' r : ℝ} {T : TransportedDatum S} {T' : TransportedDatum S'} {p : Event}
    (h : PrefixAgree T T' r) (h₀ : 0 < r) (σ : Sign) (θ : Sphere) (hp : p.1 ∈ Icc 0 r)
include h h₀ hp

theorem alphaField_eq : alphaField T σ θ p = alphaField T' σ θ p :=
  congrArg two ((h.phaseAgree h₀ σ).alpha_eq hp (mem_univ θ))

theorem betaField_eq : betaField T σ θ p = betaField T' σ θ p :=
  congrArg one ((h.phaseAgree h₀ σ).beta_eq hp (mem_univ θ))

theorem rhoField_eq : rhoField T σ θ p = rhoField T' σ θ p :=
  congrArg (Dispersive.Rays.scalar (ℝ × Space)) ((h.phaseAgree h₀ σ).rho_eq hp (mem_univ θ))

theorem betaBarField_eq : betaBarField T σ θ p = betaBarField T' σ θ p :=
  congrArg one ((h.phaseAgree h₀ σ).betaBar_eq hp (mem_univ θ))

theorem sigmaField_eq {o : T.slab.Oriented} {o' : T'.slab.Oriented}
    (ho : o.fibre p = o'.fibre p) : sigmaField T o σ θ p = sigmaField T' o' σ θ p :=
  congrArg (Dispersive.Rays.scalar (ℝ × Space))
    ((h.phaseAgree h₀ σ).sigma_eq hp (mem_univ θ) ho)

theorem dTauField_eq : dTauField T σ θ p = dTauField T' σ θ p :=
  congrArg one ((h.phaseAgree h₀ σ).dTau_eq hp (mem_univ θ))

theorem massField_eq : massField T σ θ p = massField T' σ θ p :=
  congrArg (Dispersive.Rays.scalar (ℝ × Space)) ((h.phaseAgree h₀ σ).mu_eq hp (mem_univ θ))

theorem incomingField_eq : incomingField T σ θ p = incomingField T' σ θ p :=
  congrArg (Dispersive.Rays.scalar (ℝ × Space)) ((h.phaseAgree h₀ σ).Bb_eq hp (mem_univ θ))

/-- The lengths of fields which agree at the point. -/
theorem fieldLength_eq {k : ℕ} {F F' : SlotField k} (hF : F p = F' p) :
    fieldLength T σ θ F p = fieldLength T' σ θ F' p := by
  rw [fieldLength,fieldLength,hF,h.size_eq h₀ σ θ hp]

/-- The screen volume form. -/
theorem screenVolume_eq {o : T.slab.Oriented} {o' : T'.slab.Oriented}
    (ho : o.fibre p = o'.fibre p) (X Y : ℝ × Space) :
    screenVolume T o σ θ p X Y = screenVolume T' o' σ θ p X Y := by
  have hA := h.phaseAgree h₀ σ
  rw [screenVolume,screenVolume,NormalSlab.volume,NormalSlab.volume,hA.flat_eq hp,ho,hA.T_eq hp,
    hA.N_eq hp (mem_univ θ)]

end PrefixAgree
end Curvature.Strategy.RowAgreement
