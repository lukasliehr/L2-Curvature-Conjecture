import Curvature.Aggregation.AssembledError.ClassicalMoment
import Curvature.Aggregation.PhaseTransport.Kernel
import Curvature.Dispersive.Rays.Datum
import Curvature.Optical.Buffer.Angular.PhaseBox

/-!
# The wave operator of the signed phases

For `st:fd152-4:source`. The signed phases of a transported datum satisfy
`-(Tu_σ)² + |∇u_σ|² = 0` up to the caps. The function `-v_σ = -σu_σ` is the optical function whose
normalized generator is `T + V` with `V = b∇v_σ`, hence `-σ□u_σ = □(-v_σ) = -b⁻¹τ` and
`□u_σ = σb⁻¹τ` on the closed slab.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.WaveSource

open Aggregation.AssembledError (Eikonal boxAmplitude diffSquare)
open Aggregation.PhaseTransport (metric_invertible)
open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.NormalData (Event Sign)
open Optical.SlabCalculus (Regular box box_linear)

variable {S : ℝ} (T : TransportedDatum S) (σ : Sign)

/-- `u_σ = -σ(-v_σ)`. -/
theorem phase_signed (θ : Sphere) (p : Event) :
    T.u σ (p.1,p.2,θ) = -σ.val * (T.phase σ).phase θ p := by
  change _ = -σ.val * -(σ.val * T.u σ (p.1,p.2,θ))
  linear_combination -(T.u σ (p.1,p.2,θ)) * TransportedDatum.sign_sq σ

theorem phase_regular (θ : Sphere) (m : ℕ) :
    Regular Space (Time.Domain.closedInterval T.pos) m ((T.phase σ).phase θ) := by
  intro χ hχ
  have h : ((m : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (m:ℕ∞) ≤ ⊤)
  exact (((T.phase σ).smooth_phase (mem_univ θ) χ hχ).of_le h).mono
    fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _,hz.2⟩

variable {p : Event} (hp : p.1 ∈ Icc 0 S) (θ : Sphere)
include hp

/-- The differential of the optical function `-v_σ` is null. -/
theorem optical_null : diffSquare T.slab ((T.phase σ).phase θ) p = 0 := by
  let P := T.phase σ
  have hd : diff (Time.Domain.closedInterval T.pos) (P.phase θ) p =
      T.slab.metric p (-(P.b p θ)⁻¹ • P.L p θ) := ContinuousLinearMap.ext fun X => by
    rw [PhaseSlab.du_pair P hp (mem_univ θ),map_smul,smul_apply,smul_eq_mul,neg_mul]
  have hL : T.slab.metric p (P.L p θ) (P.L p θ) = 0 := (P.laws hp (mem_univ θ)).LL
  rw [diffSquare,hd,(metric_invertible hp).inverse_apply_self,map_smul,map_smul,smul_apply,hL,
    smul_zero,smul_zero]

/-- `□u_σ = σb⁻¹τ` on the closed slab, with the null lapse and the screen trace of `-v_σ`. -/
theorem boxAmplitude_eq : boxAmplitude T.slab (T.u σ) (p.1,p.2,θ) =
    σ.val * ((T.b σ p θ)⁻¹ * PhaseSlab.tau (T.phase σ) p θ) := by
  have h : (fun q : Event => T.u σ (q.1,q.2,θ)) =
      fun q => ContinuousLinearMap.lsmul ℝ ℝ (-σ.val) ((T.phase σ).phase θ q) :=
    funext fun q => phase_signed T σ θ q
  change box T.slab (fun q => T.u σ (q.1,q.2,θ)) p = _
  rw [h,box_linear T.slab (phase_regular T σ θ 2) _ hp,Buffer.box_phase (T.phase σ) θ hp]
  change -σ.val * -((((T.phase σ).b p θ)⁻¹) * PhaseSlab.tau (T.phase σ) p θ) = _
  rw [T.phase_b hp,neg_mul_neg]

omit hp in
/-- The signed equation `-(Tu_σ)² + |∇u_σ|² = 0` up to the caps. -/
theorem eikonal : Eikonal T.slab (T.u σ) := fun p hp θ => by
  have hv : DifferentiableWithinAt ℝ ((T.phase σ).phase θ)
      (Slab.side (Time.Domain.closedInterval T.pos).carrier Space) p :=
    ((Buffer.function_contDiff ((T.phase σ).smooth_phase (mem_univ θ))) p
      ⟨hp,mem_univ _⟩).differentiableWithinAt (by simp)
  have hd : diff (E := Space) (Time.Domain.closedInterval T.pos)
      (fun q : Event => T.u σ (q.1,q.2,θ)) p = (-σ.val) •
        diff (E := Space) (Time.Domain.closedInterval T.pos) ((T.phase σ).phase θ) p := by
    rw [show (fun q : Event => T.u σ (q.1,q.2,θ)) =
      fun q => (-σ.val) • (T.phase σ).phase θ q from funext fun q => phase_signed T σ θ q,
      Buffer.diff_space,Buffer.diff_space]
    exact (hv.hasFDerivWithinAt.const_smul (-σ.val)).fderivWithin
      (Buffer.side_unique _ p ⟨hp,mem_univ _⟩)
  have h := optical_null T σ hp θ
  rw [diffSquare] at h ⊢
  rw [hd,map_smul,map_smul,smul_apply,h,smul_zero,smul_zero]

end Curvature.Strategy.WaveSource
