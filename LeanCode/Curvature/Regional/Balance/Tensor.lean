import Curvature.Regional.Balance.Pullback
import Curvature.Bel.Causal

/-!
# The Bel current of the ambient curvature in chart coordinates

The chart can reverse the orientation chosen by the prescribed frame.
The Maxwell representation of the Bel tensor is independent of that
choice. After aligning orientations, all ordered components agree.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool}

open Bel (entries value Q)

def current (R : UnitSlab terminal) (p : R.M) : Dual ℝ (TangentSpace L p) :=
  letI := tangent_finite L p
  let W := Q (R.C.metric.flat p) (R.C.frame p).orientation (R.C.metric.jetTensor 0 p)
  (Bel.firstPair W (R.T p) (R.T p)).flip (R.T p)

theorem current_apply (R : UnitSlab terminal) (p : R.M) (u : TangentSpace L p) :
    letI := tangent_finite L p
    current R p u = value (Q (R.C.metric.flat p) (R.C.frame p).orientation
      (R.C.metric.jetTensor 0 p)) u (R.T p) (R.T p) (R.T p) := rfl

theorem current_entry (R : UnitSlab terminal) (p : R.M) (i : Slot) :
    current R p (R.C.e i p) = q R (R.C.metric.jetTensor 0) p i 0 0 0 := by
  letI := tangent_finite L p
  rw [current_apply,q,Bel.entries_apply,R.C.first]
  rfl

theorem current_normal (R : UnitSlab terminal) (p : R.M) :
    current R p (R.T p) = 1/8 * length R (R.C.metric.jetTensor 0) p ^ 2 := by
  letI := tangent_finite L p
  have H := (frame R p).energy_density R.C.metric (curvature_weyl R p)
  exact H.1.trans H.2

namespace Chart
variable {R : UnitSlab terminal} {B : Region} (A : Chart R B) {z : ChartPoint}

def adapted (hz : z ∈ B.O) : Basis Slot ℝ ChartPoint :=
  (R.C.frame (A.Y z)).map (A.invertible hz).choose.symm.toLinearEquiv

theorem adapted_push (hz : z ∈ B.O) (i : Slot) : A.dY z (A.adapted hz i) = R.C.e i (A.Y z) := by
  let e := (A.invertible hz).choose
  have he : e.toContinuousLinearMap = A.dY z := (A.invertible hz).choose_spec
  rw [adapted,Basis.map_apply]
  exact (DFunLike.congr_fun he _).symm.trans (e.apply_symm_apply _)

theorem adapted_zero (hz : z ∈ B.O) : A.adapted hz 0 = B.T z := by
  apply (A.invertible hz).injective
  rw [A.adapted_push hz,R.C.e_zero]
  exact (A.observer _ hz).symm

theorem adapted_ortho (hz : z ∈ B.O) :
    Observer.LorentzFrame (B.g z).toBilinForm (A.adapted hz) 0 := by
  intro i j
  have h (u v) : R.g (A.Y z) (A.dY z u) (A.dY z v) = B.g z u v := A.metric z hz u v
  rw [ContinuousLinearMap.toBilinForm_apply,← h,A.adapted_push hz,A.adapted_push hz]
  exact R.C.orthonormal _ _ _

theorem curvature_entries (hz : z ∈ B.O) :
    entries (A.adapted hz) (B.curvature z) =
      entries (R.C.frame (A.Y z)) (R.C.metric.jetTensor 0 (A.Y z)) := by
  letI := tangent_finite L (A.Y z)
  funext i j k l
  rw [Bel.entries_apply,Bel.entries_apply,A.curvature hz]
  simp only [A.adapted_push hz]
  rfl

theorem bel_entries (hz : z ∈ B.O) :
    entries (A.adapted hz) (B.bel z) = q R (R.C.metric.jetTensor 0) (A.Y z) := by
  letI := tangent_finite L (A.Y z)
  let b := A.adapted hz
  have hb : Observer.LorentzFrame (B.flat hz).toLinearMap b 0 := A.adapted_ortho hz
  have hc : Observer.LorentzFrame (R.C.metric.flat (A.Y z)).toLinearMap (R.C.frame (A.Y z)) 0 :=
    R.C.orthonormal _
  have he : Q (B.flat hz) Region.basis.orientation (B.curvature z) =
      Q (B.flat hz) b.orientation (B.curvature z) := by
    refine Bel.entries_ext b (fun i j k l => ?_)
    exact (Bel.Q_maxwell (B.curvature_weyl hz) hb _ b i j k l).trans
      (Bel.Q_maxwell (B.curvature_weyl hz) hb _ b i j k l).symm
  rw [B.bel_eq hz,he,q,Bel.Q_frame _ hb,Bel.Q_frame _ hc,Bel.entries_leftDual hb rfl,
    Bel.entries_leftDual hc rfl]
  rw [show entries b (B.curvature z) = _ from A.curvature_entries hz]

theorem P_apply (hz : z ∈ B.O) (u : ChartPoint) :
    B.P z u = current R (A.Y z) (A.dY z u) := by
  have he : (B.P z).toLinearMap = (current R (A.Y z)).comp (A.dY z).toLinearMap := by
    apply (A.adapted hz).ext
    intro i
    change B.P z (A.adapted hz i) = current R (A.Y z) (A.dY z (A.adapted hz i))
    rw [A.adapted_push hz,current_entry,← A.bel_entries hz,Bel.entries_apply,A.adapted_zero hz]
    rfl
  exact DFunLike.congr_fun he u

theorem density (hz : z ∈ B.O) :
    B.P z (B.T z) = 1/8 * length R (R.C.metric.jetTensor 0) (A.Y z) ^ 2 := by
  rw [A.P_apply hz,show A.dY z (B.T z) = _ from A.observer _ hz,current_normal]

end Chart
end Curvature.Regional.Balance
