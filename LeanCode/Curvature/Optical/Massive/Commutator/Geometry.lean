import Curvature.Optical.CutTrace.Transport
import Curvature.Optical.Massive.Rows.Formula

/-!
# Transported frame coefficients, including both caps

The time derivatives of the frame and of the rotation in coordinates
determine the time derivative of their contraction. The latter uses
the coframe inverse once and gives the two signed components of Q.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Massive.Commutator

open Sharp (X)
open CutTrace (Base Pair entry first second coefficient rotation)
open SectionCurl.Commutator (strip D T Z)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Hodge.Setting s E M) {z : Base}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "U" => ClosedData.cylinder 0 s X

def K (i j : Pair) : Base → ℝ := second H H.K i j

def Q (i : Pair) : Base → ℝ := first H H.torsionQ i

def twist (i : Pair) (x : Base) :=
  (if i = 0 then Q H 1 x else 0) - (if i = 1 then Q H 0 x else 0)

def connection (i : Pair) (x : Base) := ∑ j, entry H i j x * rotation H j x

theorem K_apply (hz : z ∈ U) (i j : Pair) :
    K H i j z = H.γ z (H.A z (H.e z.1 z.2 i)) (H.e z.1 z.2 j) :=
  (H.P.A_apply (H.on_face hz) _ _).symm

theorem K_smooth (i j : Pair) : ContDiffOn ℝ ∞ (K H i j) U := by
  refine (H.γ_smooth.clm_apply (H.A_smooth.clm_apply (H.parallel.smooth i))
    |>.clm_apply (H.parallel.smooth j)).congr ?_
  exact fun _ hz => K_apply H hz i j

theorem connection_smooth (i : Pair) : ContDiffOn ℝ ∞ (connection H i) U :=
  ContDiffOn.sum fun j _ =>
    (CutTrace.entry_smooth H i j).mul (CutTrace.rotation_smooth H j)

theorem frame_time (hz : z ∈ U) (i j : Pair) :
    HasDerivWithinAt (fun r => entry H i j (r,z.2))
      (-(∑ k, K H i k z * entry H k j z)) (Icc 0 s) z.1 := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj j
  have he := L.hasFDerivAt.comp_hasDerivWithinAt z.1 (H.parallel.derivative z.1 hz.1 z.2 i)
  refine he.congr_deriv ?_
  have h := congrArg L (CutTrace.frameExpansion H hz (H.A z (H.e z.1 z.2 i)))
  rw [map_sum] at h
  rw [map_neg, h]
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul,K_apply H hz]; rfl

theorem rotation_time (hz : z ∈ U) (j : Pair) :
    HasDerivWithinAt (fun r => rotation H j (r,z.2))
      (coefficient H j 0 z * Q H 1 z - coefficient H j 1 z * Q H 0 z) (Icc 0 s) z.1 :=
  H.rotation_derivative H.parallel.smooth H.parallel.ortho H.parallel.derivative
    hz.1 z.2 (Sharp.Frame.basis j)

theorem twist_eq (hz : z ∈ U) (i : Pair) :
    (∑ j, entry H i j z *
      (coefficient H j 0 z * Q H 1 z - coefficient H j 1 z * Q H 0 z)) = twist H i z := by
  simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
    CutTrace.frame_coframe H hz, ite_mul, one_mul, zero_mul, twist]

theorem connection_time (hz : z ∈ U) (i : Pair) :
    HasDerivWithinAt (fun r => connection H i (r,z.2))
      (-(∑ k, K H i k z * connection H k z) + twist H i z) (Icc 0 s) z.1 := by
  simp only [connection, Fin.sum_univ_two]
  refine (((frame_time H hz i 0).mul (rotation_time H hz 0)).add
    ((frame_time H hz i 1).mul (rotation_time H hz 1))).congr_deriv ?_
  rw [← twist_eq H hz]
  simp only [Fin.sum_univ_two]
  ring

theorem frame_D (hz : z ∈ U) (i j : Pair) :
    D J SectionCurl.Commutator.T (entry H i j) z = -(∑ k, K H i k z * entry H k j z) := by
  have ht := SectionCurl.Commutator.D_time («J» := J) (CutTrace.entry_smooth H i j) hz
  have hu := (J).uniqueDiff _ hz.1
  exact (ht.derivWithin hu).symm.trans ((frame_time H hz i j).derivWithin hu)

theorem connection_D (hz : z ∈ U) (i : Pair) :
    D J SectionCurl.Commutator.T (connection H i) z = -(∑ k, K H i k z * connection H k z) + twist H i z := by
  have ht := SectionCurl.Commutator.D_time («J» := J) (connection_smooth H i) hz
  have hu := (J).uniqueDiff _ hz.1
  exact (ht.derivWithin hu).symm.trans ((connection_time H hz i).derivWithin hu)

theorem twist_smooth (i : Pair) : ContDiffOn ℝ ∞ (twist H i) U := by
  have h := SectionCurl.Commutator.D_smooth («J» := J) SectionCurl.Commutator.T (connection_smooth H i)
  have he : ContDiffOn ℝ ∞ (fun z => ∑ k, K H i k z * connection H k z) U :=
    ContDiffOn.sum fun k _ => (K_smooth H i k).mul (connection_smooth H k)
  refine (h.add he).congr fun z hz => ?_
  rw [connection_D H hz]
  ring

end Curvature.Optical.Massive.Commutator
