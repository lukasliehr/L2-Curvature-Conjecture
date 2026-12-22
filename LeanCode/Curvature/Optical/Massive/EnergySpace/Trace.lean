import Curvature.Optical.Hodge.Analysis.Time
import Curvature.Sharp.EnergyEnvelope
import Curvature.Sharp.Euclidean.Energy
import Curvature.Sharp.Sobolev.Real

/-!
# Literal-time traces of real component lists

For `st:fm110-2:energy-space`, no positive-order information is
needed at a specific time after the Euclidean energy has been
constructed. The real subspace is closed, and the continuous
half-order path takes values there at every included time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab Cutoff RealEnergy)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs Gradient)

variable {s t : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (C : Cutoff) (u : RealEnergy s V)

theorem timeValue : Hodge.TimeValue s u.v u.value := ⟨u.value_continuous,u.value_joint⟩

theorem classical {f : ℝ × X → V} (he : u.v =ᵐ[slab s] f)
    (h : ContinuousOn f (Icc 0 s ×ˢ univ)) (ht : t ∈ Icc 0 s) :
    ⇑(u.value t) =ᵐ[volume] fun x => f (t,x) :=
  ((timeValue u).congr he).classical u.pos h ht

theorem half_real (ht : t ∈ Icc 0 s) :
    u.complex.halfPath C t ∈ Hs.realSpace (1/2) 2 V :=
  Sharp.RealEnergy.real_of_physical (by norm_num)
    ((u.complex.halfPath_physical C ht).trans (u.embed_value ht).symm)

open scoped Classical in
def path (t : ℝ) : Hs.realSpace (1/2) 2 V :=
  if ht : t ∈ Icc 0 s then ⟨u.complex.halfPath C t,half_real C u ht⟩ else 0

theorem path_val (ht : t ∈ Icc 0 s) :
    (path C u t).val = u.complex.halfPath C t := by rw [path,dif_pos ht]

theorem path_continuous : ContinuousOn (path C u) (Icc 0 s) :=
  Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    ((u.complex.halfPath_continuous C).congr fun _ => path_val C u)

theorem path_physical (ht : t ∈ Icc 0 s) :
    Hs.realPhysical (by norm_num) (path C u t) = u.value t := by
  apply Sobolev.embedL2_injective
  rw [Hs.embedL2_realPhysical,path_val C u ht,u.complex.halfPath_physical C ht,u.embed_value ht]

theorem path_initial : path C u 0 = u.initial :=
  Subtype.ext ((path_val C u (left_mem_Icc.mpr u.pos.le)).trans
    (u.complex.halfPath_initial C))

theorem path_size (ht : t ∈ Icc 0 s) : ‖path C u t‖ₑ ≤ 35 * u.size := by
  rw [u.size_complex]
  change ‖(path C u t).val‖ₑ ≤ _
  rw [path_val C u ht]
  refine le_trans ?_ (u.complex.energy_envelope C).2.2.2.2
  exact le_iSup₂_of_le t ht le_rfl

def traceCost := 35 + Sharp.PlaneSobolev.C (1/2) * 35

include C in
theorem trace_bound (ht : t ∈ Icc 0 s) :
    realSize (1/2) (u.value t) + eLpNorm (u.value t) 4 volume ≤ ENNReal.ofReal traceCost * u.size := by
  have h := path_size C u ht
  rw [← path_physical C u ht,Sharp.Euclidean.realSize_physical]
  refine (add_le_add h ((Sharp.PlaneSobolev.real_four (path C u t)).trans
    (mul_le_mul_right h _))).trans_eq ?_
  have hp := Sharp.PlaneSobolev.C_pos (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  rw [traceCost,ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul hp.le,ENNReal.ofReal_ofNat,add_mul,mul_assoc]

include C in
theorem sup_bound : (⨆ r ∈ Icc 0 s, realSize (1/2) (u.value r) +
    eLpNorm (u.value r) 4 volume) ≤ ENNReal.ofReal traceCost * u.size :=
  iSup₂_le fun _ => trace_bound C u

set_option maxHeartbeats 550000 in
theorem space_sq :
    eLpNorm u.space 2 (time s) ^ 2 = eLpNorm u.v 2 (slab s) ^ 2 + eLpNorm u.dx 2 (slab s) ^ 2 := by
  have he : eLpNorm u.space 2 (time s) = eLpNorm u.complex.space 2 (time s) := by
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [u.space_exists.choose_spec.2] with t ht
    change ‖(u.space t).val‖ = ‖u.complex.space t‖
    exact congrArg norm (show (u.space t).val = u.complex.space t from ht)
  have hv : eLpNorm u.complex.v 2 (slab s) = eLpNorm u.v 2 (slab s) :=
    eLpNorm_congr_norm_ae (.of_forall fun z => Sobolev.Complexified.embed.norm_map (u.v z))
  have hg : eLpNorm u.complex.dx 2 (slab s) = eLpNorm u.dx 2 (slab s) :=
    eLpNorm_congr_norm_ae (.of_forall fun z => Sobolev.norm_embedGradient (u.dx z))
  rw [he,u.complex.space_sq,hv,hg]

end Curvature.Optical.Massive.EnergySpace
