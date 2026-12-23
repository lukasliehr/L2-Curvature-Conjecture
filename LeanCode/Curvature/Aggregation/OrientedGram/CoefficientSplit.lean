import Curvature.Aggregation.OrientedGram.PairTerms
import Curvature.Optical.HessianProjection.AngleDerivatives
import Curvature.Optical.HessianProjection.Second.Angles
import Curvature.Optical.HessianProjection.Torsion

/-!
# The splitting of the transport coefficient

For Lemma `st:fd144-2:compact`. The transport formula of `q = s-1` in the reverse order of the two
angles gives `Lq/q = -d - d' + χ'(U,U)/q - (ζ'+k₁')(U) - q k(N',N')`. The acceleration
`α' = -Π'∇log b'` and `ζ' = k₁' + d_{P'}log b'` give `2Ξ'(U) = (ζ'+k₁')(U)`. Therefore
`H = τ - Lq/q = d + d' + qC_B` with the canonical coefficient `C_B = F`, and multiplication by
`c₊ = ia/(λ'q)` gives `c₊H = c₊(d+d') + iaC_B/λ'`.
-/

open Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (slice_symm)
open Optical.NormalData (Event)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D) {q : Event}
    (hq : q.1 ∈ J.carrier) (θ θ' : Sphere)
include hq

/-- Exchange of the two angles: `q` is symmetric and `V(ω',ω) = U(ω,ω')`. -/
theorem reverse_angles : Canonical.s P q θ' θ = Canonical.s P q θ θ' ∧
    Canonical.q P q θ' θ = Canonical.q P q θ θ' ∧
    Canonical.V P q θ' θ = Canonical.U P q θ θ' ∧
    (diff J (fun p => Canonical.q P p θ' θ) q : ℝ × Space →L[ℝ] ℝ) =
      diff J (fun p => Canonical.q P p θ θ') q := by
  have hs (r : Event) (hr : r.1 ∈ J.carrier) : Canonical.s P r θ' θ = Canonical.s P r θ θ' :=
    Canonical.s_symm P hr
  refine ⟨hs q hq,congrArg (· - 1) (hs q hq),?_,
    fderivWithin_congr (fun r hr => congrArg (· - 1) (hs r hr.1)) (congrArg (· - 1) (hs q hq))⟩
  rw [Canonical.V,Canonical.U,hs q hq]

/-- `2Ξ'(U) = (ζ'+k₁')(U)`, by the acceleration identity of the second phase. -/
theorem torsion_identity : 2 * Canonical.z P q θ θ' =
    Canonical.zeta P q θ' (Canonical.U P q θ θ') + Canonical.k₁ P q θ' (Canonical.U P q θ θ') := by
  have h₁ := (Canonical.angle_pairings P hq (mem_univ θ) (mem_univ θ')).1
  have h₂ := (Canonical.alpha_eq P hq (mem_univ θ')).1
  have h₄ : PhaseSlab.projN P q θ' (Canonical.U P q θ θ') = Canonical.U P q θ θ' := by
    rw [PhaseSlab.projN_apply,h₁,zero_smul,sub_zero]
  have h₅ : D.slice q (D.grad q fun p => Real.log (P.b p θ')) (Canonical.U P q θ θ') =
      diff J (fun p => Real.log (P.b p θ')) q ((0:ℝ),Canonical.U P q θ θ') := by
    change D.slice q (D.grad q (P.logb θ')) _ = diff J (P.logb θ') q _
    rw [PositivePhase.grad_diff (P.smooth_logb (mem_univ θ')) hq]
    exact Canonical.raise_pair (D := D) hq _ _
  have h₆ : D.slice q (Canonical.alpha P q θ') (Canonical.U P q θ θ') =
      -diff J (fun p => Real.log (P.b p θ')) q ((0:ℝ),Canonical.U P q θ θ') := by
    rw [h₂,map_neg,neg_apply,slice_symm D hq,
      Canonical.pair_projN P h₁,slice_symm D hq,h₅]
  have h₇ : Canonical.zeta P q θ' (Canonical.U P q θ θ') =
      Canonical.k₁ P q θ' (Canonical.U P q θ θ') +
        diff J (fun p => Real.log (P.b p θ')) q ((0:ℝ),Canonical.U P q θ θ') := by
    rw [Canonical.zeta_eq]
    refine congrArg _ ?_
    change diff J (fun p => Real.log (P.b p θ')) q ((0:ℝ),PhaseSlab.projN P q θ' _) = _
    rw [h₄]
  have h₈ : Canonical.z P q θ θ' = Canonical.zeta P q θ' (Canonical.U P q θ θ') +
      1/2 * D.slice q (Canonical.alpha P q θ')
        (PhaseSlab.projN P q θ' (Canonical.U P q θ θ')) := rfl
  rw [h₈,h₄,h₆]
  linarith

/-- `H = d + d' + qC_B` where `q ≠ 0`. -/
theorem coefficient_split (h₀ : Canonical.q P q θ θ' ≠ 0) : firstCoefficient P q θ θ' =
    Canonical.nonaffinity P q θ + Canonical.nonaffinity P q θ' +
      Canonical.q P q θ θ' * Canonical.F P q θ θ' := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := reverse_angles P hq θ θ'
  have hN : PhaseSlab.normal P q θ' ≠ PhaseSlab.normal P q θ := fun h => h₀ (by
    rw [Canonical.q,Canonical.s,h,PhaseSlab.normal_unit P hq (mem_univ θ),sub_self])
  have h₅ := (Canonical.angles_quotient P hq (mem_univ θ') (mem_univ θ) hN).2
  rw [Canonical.transportQ,h₄,h₂,h₃,← torsion_identity P hq θ θ'] at h₅
  rw [firstCoefficient,h₅,Canonical.F,Canonical.Z,Canonical.K]
  field_simp
  ring

/-- `c₊H = c₊(d+d') + iaC_B/λ'`, an identity of scalar amplitudes where `q ≠ 0`. -/
theorem amplitude_split (h₀ : Canonical.q P q θ θ' ≠ 0) {l' : ℝ} (hl : l' ≠ 0) :
    Canonical.cPlus P q θ θ' l' * (firstCoefficient P q θ θ' : ℂ) =
      Canonical.cPlus P q θ θ' l' *
        ((Canonical.nonaffinity P q θ + Canonical.nonaffinity P q θ' : ℝ) : ℂ) +
      Complex.I * (Canonical.a P q θ : ℂ) * (Canonical.F P q θ θ' : ℂ) / (l' : ℂ) := by
  have h₁ : (Canonical.q P q θ θ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
  have h₂ : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  rw [coefficient_split P hq θ θ' h₀,Canonical.cPlus]
  push_cast
  field_simp

end Curvature.Aggregation.OrientedGram
