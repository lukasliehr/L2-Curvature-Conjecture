import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Frame

/-!
# Directional derivative bounds from leaf lengths

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). All
covariant slots remain ambient. Only the direction of differentiation
is resolved in the two tangent vectors.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Elliptic

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form Mat form_symm)
open Continuity (length frame)
open LapseMultipliers (length_sq vector_length)
variable {r t : ℕ}

def toFrame (G : Mat 3) : AmbientTensor r t →ₗ[ℝ] AmbientTensor r t where
  toFun := Norms.change (Norms.dual G) (Continuity.invRoot G)
  map_add' v w := by ext i; simp [Norms.change_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    simp [Norms.change_apply,Finset.mul_sum,mul_left_comm]

def tensorLinear (F : Phase) (g : Field) (w : Sphere)
    (A : Ambient → AmbientTensor r t) (x : Ambient) : Ambient →ₗ[ℝ] AmbientTensor r t where
  toFun := F.tensorD g w A x
  map_add' u v := by
    ext i
    simp only [Phase.tensorD,array,WithLp.ofLp_toLp,Tensor.covar_apply,entries,Matrix.of_apply,
      Tensor.frameMatrix_apply,map_add,add_apply,PiLp.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    ext i
    simp only [Phase.tensorD,array,WithLp.ofLp_toLp,Tensor.covar_apply,entries,Matrix.of_apply,
      Tensor.frameMatrix_apply,map_smul,smul_apply,PiLp.smul_apply,smul_eq_mul,mul_assoc,
      ← Finset.mul_sum,RingHom.id_apply]
    ring

def JLinear (F : Phase) (g : Field) (w : Sphere) (A : Ambient → AmbientTensor 0 2)
    (x : Ambient) : Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap {
    toFun := J F g w A x
    map_add' u v := by
      change sharp _ (tensorLinear F g w A x (u+v)) = _
      rw [map_add]
      ext1 z
      simp only [sharp,ContinuousLinearMap.comp_apply,← covTwoL_apply,map_add,add_apply]
      rfl
    map_smul' c u := by
      change sharp _ (tensorLinear F g w A x (c • u)) = _
      rw [map_smul]
      ext1 z
      simp only [sharp,ContinuousLinearMap.comp_apply,← covTwoL_apply,map_smul,smul_apply,
        RingHom.id_apply]
      rfl }

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum T CL ε g k F) {x : Ambient}

local notation "N" => F.N g w
local notation "e" => F.leafFrame g w
set_option maxHeartbeats 480000
include H

theorem tangent_linear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hx : x ∈ F.S w) (Z : Ambient) (hz : F.du w x Z = 0) (A : Ambient →ₗ[ℝ] E) :
    ‖A Z‖ ≤ √(∑ i, ‖A (e x i)‖^2) * length (g x) Z := by
  have hp := H.ambient.data.positive
  have hn : form (g x) Z (N x) = 0 := by
    have hh := F.projected_unit hp w x Z (H.inverse.unit hp w hx)
    rwa [F.projection_fixed w hp H.inverse hx Z hz] at hh
  have he := LapseMultipliers.resolve H hx Z
  rw [hn,zero_smul,add_zero] at he
  have hc := congrArg (form (g x) Z) he
  simp only [map_sum,map_smul,smul_eq_mul,← sq] at hc
  conv_lhs => rw [← he,map_sum]
  simp only [map_smul]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  refine (Real.sum_mul_le_sqrt_mul_sqrt ..).trans_eq ?_
  simp only [sq_abs,hc]
  exact mul_comm _ _

theorem tensorD_length_le (hx : x ∈ F.S w) (Z : Ambient) (hz : F.du w x Z = 0)
    (A : Ambient → AmbientTensor r t) :
    Norms.length (g x) (F.tensorD g w A x Z) ≤ F.tensorPLength g w A x * length (g x) Z :=
  tangent_linear_le H hx Z hz ((toFrame (g x)).comp (tensorLinear F g w A x))

theorem vectorD_length_le (hx : x ∈ F.S w) (Z : Ambient) (hz : F.du w x Z = 0)
    (V : Ambient → Ambient) :
    length (g x) (F.vectorD g w V x Z) ≤ F.vectorPLength g w V x * length (g x) Z := by
  have hp := H.ambient.data.positive x
  rw [← vector_length hp,Phase.vectorPLength]
  conv_rhs => arg 1; simp only [← vector_length hp]
  exact tangent_linear_le H hx Z hz ((toFrame (g x)).comp
    (LapseMultipliers.vector.toLinearMap.comp (F.vectorDCLM g w x V).toLinearMap))

end Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
