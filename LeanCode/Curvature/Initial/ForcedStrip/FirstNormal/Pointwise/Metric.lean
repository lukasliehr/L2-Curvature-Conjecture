import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.First

/-!
# Ambient derivative and metric lengths in the first variation

Lemma 49.22 (`st:initial-angular:W-bounds`). The strip derivative of
the Cartesian array of k agrees with the ambient derivative measured
in (S1). Keep all three slots in the same metric frame.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open Sobolev (sum_coord_axis axis)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "p" => F.dP g w (F.a g w)
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


theorem covTwo_k (k : Field) (x : Ambient) : covTwo (kArray k x) = field k x := rfl

theorem covTwo_frame {G : Mat 3} (hp : G.PosDef) (A : AmbientTensor 0 2) :
    Norms.length G A ^ 2 = ∑ i, ∑ j, covTwo A (frame G i) (frame G j) ^ 2 := by
  rw [covTwo_sq hp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← frame_sq hp]
    simp only [sharp_pair hp]

theorem ambient_linear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Mat 3} (hp : G.PosDef) (A : Ambient →ₗ[ℝ] E) (Z : Ambient) :
    ‖A Z‖ ≤ √(∑ i, ‖A (frame G i)‖ ^ 2) * length G Z := by
  conv_lhs => rw [← Continuity.frame_resolution hp Z,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_smul,norm_smul,Real.norm_eq_abs,
    form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian) (frame G _) Z]
  refine (Real.sum_mul_le_sqrt_mul_sqrt ..).trans_eq ?_
  simp only [sq_abs,frame_sq hp,Real.sqrt_sq (show 0 ≤ length G Z from Real.sqrt_nonneg _)]
  exact mul_comm _ _

include H

theorem tensor_direction_le {r t : ℕ} (w : Sphere)
    (A : Ambient → AmbientTensor r t) (x Y : Ambient) :
    Norms.length (g x) (F.tensorD g w A x Y) ≤ F.tensorDLength g w A x * length (g x) Y :=
  ambient_linear_le (H.ambient.data.positive x) ((toFrame (g x)).comp (tensorLinear F g w A x)) Y

theorem vector_direction_le (w : Sphere) (V : Ambient → Ambient) (x Y : Ambient) :
    length (g x) (F.vectorD g w V x Y) ≤ F.vectorDLength g w V x * length (g x) Y := by
  have hp := H.ambient.data.positive x
  rw [← LapseMultipliers.vector_length hp,Phase.vectorDLength]
  conv_rhs => arg 1; simp only [← LapseMultipliers.vector_length hp]
  exact ambient_linear_le hp ((toFrame (g x)).comp
    (LapseMultipliers.vector.toLinearMap.comp (F.vectorDCLM g w x V).toLinearMap)) Y

theorem tensor_leaf_le {r t : ℕ} (hx : x ∈ F.S w)
    (A : Ambient → AmbientTensor r t) (i : Fin 2) :
    Norms.length (g x) (F.tensorD g w A x (L x i)) ≤ F.tensorDLength g w A x := by
  have h := tensor_direction_le H w A x (L x i)
  rwa [leaf_length H hx,mul_one] at h

theorem vector_leaf_le (hx : x ∈ F.S w) (V : Ambient → Ambient) (i : Fin 2) :
    length (g x) (F.vectorD g w V x (L x i)) ≤ F.vectorDLength g w V x := by
  have h := vector_direction_le H w V x (L x i)
  rwa [leaf_length H hx,mul_one] at h

theorem smooth_kArray : ContDiff ℝ ∞ (kArray k) := by
  refine (contDiff_piLp 2).mpr ?_
  intro I
  exact (RicciCoordinates.coord (I.2 0) (I.2 1)).contDiff.comp H.ambient.data.tensor

theorem derivative_kArray (hx : x ∈ F.S w) (Y Z U : Ambient) :
    covTwo (F.tensorD g w (kArray k) x Y) Z U = Chart.formD (field g) (field k) x Y Z U := by
  have hk := (contDiffOn_univ.mp
    (RicciCoordinates.field_regular H.ambient.data.tensor.contDiffOn)).differentiable (by simp) x
  have he : covTwoL ∘ kArray k = field k := rfl
  have hd := (covTwoL.hasFDerivAt.comp_hasFDerivWithinAt x
    ((smooth_kArray H).differentiable (by simp) x).differentiableWithinAt.hasFDerivWithinAt).fderivWithin
    (F.unique w x hx)
  rw [he,hk.fderivWithin (F.unique w x hx)] at hd
  rw [covTwo_tensorD,covTwo_k,Chart.formD_apply hk,hd,ContinuousLinearMap.comp_apply,
    covTwoL_apply,sub_add_eq_sub_sub]

theorem derivativeLength_eq (hx : x ∈ F.S w) :
    Continuity.derivativeLength g k x = F.tensorDLength g w (kArray k) x := by
  simp only [Continuity.derivativeLength,Continuity.norm₃,Phase.tensorDLength,
    covTwo_frame (H.ambient.data.positive x),derivative_kArray H hx]

theorem dk_le (w : Sphere) :
    Norms.stripLp F g w 2 (F.tensorDLength g w (kArray k)) ≤ ENNReal.ofReal (CL * ε) := by
  have he : F.tensorDLength g w (kArray k) =ᵐ[(Continuity.dV g).restrict (F.S w)]
      Continuity.derivativeLength g k := by
    filter_upwards [ae_restrict_mem (Volume.closed w F).measurableSet] with z hz
    exact (derivativeLength_eq H hz).symm
  rw [Norms.stripLp,eLpNorm_congr_ae he]
  exact (eLpNorm_mono_measure _ (Measure.restrict_le_self)).trans
    ((le_add_self).trans ((le_add_self).trans H.ambient.size))

end Curvature.Initial.ForcedStrip.FirstNormal
