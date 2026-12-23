import Curvature.Aggregation.PreparedPair.SlabSeed

/-!
# The commutator of the null generator and the normal

For Lemma `st:fm144-3:compact-normal`. By `𝐃_L N = (k₁ - d_P log n)^♯ - dT` and
`𝐃_N L = -ζ^♯ - k(N,N) L` one has
`[L,N] = (N log n) L + d N + (ζ + k₁ - d_P log n)^♯`, also at the two faces. Hence
`L(Nf) = N(Lf) + [L,N]f` for a function which is smooth on the closed slab.
-/

open Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation.CompactNormal

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (cov_bracket k₁ nonaffinity normalSlope raise screenD sharp_spatial
  slabBracket zeta)
open Optical.NormalData (Event)
open Optical.PhaseSlab (cov_N proj_slice)
open OrientedGram (point_differentiable)
open Slab (side)

variable {J : Time.Domain} {D : NormalSlab J Space Space} (P : SpherePhase D)

/-- The logarithm of the lapse. -/
def logLapse (D : NormalSlab J Space Space) (p : Event) : ℝ := Real.log (D.n p)

/-- The covector `ζ + k₁ - d_P log n` of the slice. -/
def commutatorForm (p : Event) (θ : Sphere) : Space →L[ℝ] ℝ :=
  zeta P p θ + k₁ P p θ - screenD P p θ (logLapse D)

variable {p : Event} (θ : Sphere)

/-- `[L,N] = (N log n) L + d N + (ζ + k₁ - d_P log n)^♯`. -/
theorem normal_bracket (hp : p.1 ∈ J.carrier) :
    slabBracket J (fun r => P.L r θ) (fun r => P.N r θ) p =
      normalSlope P (logLapse D) θ p • P.L p θ + nonaffinity P p θ • P.N p θ +
        ((0:ℝ),raise D p (commutatorForm P p θ)) := by
  have l := P.laws hp (mem_univ θ)
  have h₁ := l.normal_along
  have h₂ := l.along_N
  have h₃ : (P.jet p θ).sharp ((P.jet p θ).zeta + (P.jet p θ).U) =
      ((0:ℝ),raise D p (commutatorForm P p θ)) := by
    refine (sharp_spatial P hp (mem_univ θ) ?_).trans (Prod.ext rfl (congrArg (raise D p) ?_))
    · change (P.jet p θ).zeta (P.jet p θ).T + (P.jet p θ).U (P.jet p θ).T = 0
      rw [← l.zeta_proj,← l.U_proj,l.proj_T,map_zero,map_zero,add_zero]
    · refine ContinuousLinearMap.ext fun Y => ?_
      change (P.jet p θ).zeta (0,Y) + ((P.jet p θ).k (P.N p θ) (P.proj p θ (0,Y)) -
        diff J P.logn p (P.proj p θ (0,Y))) = _
      rw [proj_slice]
      exact (add_sub_assoc _ _ _).symm
  have h₄ : (P.jet p θ).sharp ((P.jet p θ).zeta + (P.jet p θ).U) =
      (P.jet p θ).sharp (P.jet p θ).zeta + (P.jet p θ).sharp (P.jet p θ).U := map_add _ _ _
  rw [← cov_bracket D hp,cov_N P hp (mem_univ θ),← h₃,h₄]
  change (P.jet p θ).DL (P.jet p θ).L - (P.jet p θ).DT (P.jet p θ).L -
    (P.jet p θ).DL (P.jet p θ).N = (P.jet p θ).qn • (P.jet p θ).L +
      (P.jet p θ).d • (P.jet p θ).N + _
  rw [h₁,h₂,Jet.L,Jet.d]
  module

/-- `L(Nf) = N(Lf) + (N log n) Lf + d Nf + ⟨(ζ + k₁ - d_P log n)^♯,∇f⟩`. -/
theorem normal_commutator {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (side J.carrier Space))
    (hp : p ∈ side J.carrier Space) :
    diff J (normalSlope P f θ) p (P.L p θ) =
      normalSlope P (fun r => diff J f r (P.L r θ)) θ p +
        (normalSlope P (logLapse D) θ p * diff J f p (P.L p θ) +
          nonaffinity P p θ * normalSlope P f θ p +
            diff J f p ((0:ℝ),raise D p (commutatorForm P p θ))) := by
  have hN : ContDiffOn ℝ ∞ (fun r => P.N r θ) (side J.carrier Space) :=
    contDiffOn_const.prodMk (pair_fields_smooth P θ θ).1
  have hL : ContDiffOn ℝ ∞ (fun r => P.L r θ) (side J.carrier Space) :=
    Buffer.vector_contDiff (P.smooth_L (mem_univ θ))
  have h := VectorField.fderivWithin_apply_lieBracket (𝕜 := ℝ) (hf p hp)
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    (Buffer.side_unique J) (side_dense J Space hp) hp
      ((hN p hp).differentiableWithinAt (by simp)) ((hL p hp).differentiableWithinAt (by simp))
  have hb : VectorField.lieBracketWithin ℝ (fun r => P.L r θ) (fun r => P.N r θ)
      (side J.carrier Space) p = slabBracket J (fun r => P.L r θ) (fun r => P.N r θ) p := by
    rw [slabBracket,preferred,rep_space,rep_space]
    rfl
  rw [hb,normal_bracket P θ hp.1,map_add,map_add,map_smul,map_smul] at h
  exact eq_add_of_sub_eq' h.symm

end Curvature.Aggregation.CompactNormal
