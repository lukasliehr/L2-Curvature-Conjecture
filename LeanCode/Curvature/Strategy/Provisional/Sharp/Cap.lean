import Curvature.Optical.InitialCap.Slab.BranchCap
import Curvature.Optical.InitialCap.Slab.CapRows
import Curvature.Strategy.Provisional.CapBounds
import Curvature.Strategy.Provisional.Frame.Fields

/-!
# The cap of a graph face

For Lemma `st:fd152-2:sharp`. The cap fields of the graph branch are the fields of
`st:fd152-2:cap-bounds` in the same labels, so the three cap rows of the prefix hold with the
constant of the cap bounds.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.PrefixLabels

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Optical
open Optical.BoundaryOptics (slab)
open Optical.Bootstrap (CapFields)
open Optical.InitialCap (branchPhase branch_fields)
open Optical.NormalData (Event Sign)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The cap fields of the branch are the fields of the prefix at time zero along the section. -/
theorem branch_cap : (L.branch H σ θ).cap c =
    (L.capSection σ θ c).capFields (capArrays T σ) := by
  refine (branch_fields (L.branch H σ θ) (z := c) (L.capSection σ θ c)
    (fun y => L.capSection_X σ θ c y) (capArrays T σ).g (capArrays T σ).k).trans ?_
  have hz (x : Space) : ((0,x) : ℝ × Space) ∈ slab S := ClosedData.mem (zero_time T)
  have hp (x : Space) : ((0,x) : ℝ × Space).1 ∈ Icc 0 S := zero_time T
  have I := capDatum_input T σ θ
  let R := (branchPhase (L.branch H σ θ)).arrays (capArrays T σ).g (capArrays T σ).k
  have hn : (capArrays T σ).n = R.n := rfl
  have hP : (capArrays T σ).proj θ = R.proj θ := funext fun x => ContinuousLinearMap.ext fun v =>
    congrArg Prod.snd ((T.phase_proj (hp x) ((0:ℝ),v)).symm.trans (I.proj (hz x) ((0:ℝ),v)))
  have hχ : (capArrays T σ).chi θ = R.chi θ := funext fun x => ContinuousLinearMap.ext fun v =>
    ContinuousLinearMap.ext fun w => I.chi (hz x) ((0:ℝ),v) ((0:ℝ),w)
  have hk : (capArrays T σ).kP θ = R.kP θ := funext fun x => ContinuousLinearMap.ext fun v =>
    ContinuousLinearMap.ext fun w => jet_eta I (hz x) ((0:ℝ),v) ((0:ℝ),w)
  have hτ : (capArrays T σ).tau θ = R.tau θ := funext fun x => jet_trace I (hz x) (mem_univ θ)
  have hκ : (capArrays T σ).kappa θ = R.kappa θ := funext fun x =>
    ContinuousLinearMap.ext fun v => I.kappa (hz x) ((0:ℝ),v)
  have hU : (capArrays T σ).kappaBar θ = R.kappaBar θ := funext fun x =>
    ContinuousLinearMap.ext fun v => jet_kappaBar I (hz x) ((0:ℝ),v)
  have hζ : (capArrays T σ).zeta θ = R.zeta θ := funext fun x =>
    ContinuousLinearMap.ext fun v => I.zeta (hz x) ((0:ℝ),v)
  have hb : (capArrays T σ).dlogb θ = R.dlogb θ := funext fun x =>
    ContinuousLinearMap.ext fun v => jet_logb I (hz x) ((0:ℝ),v)
  have hd : (capArrays T σ).d θ = R.d θ := funext fun x => (jet_defects I (hz x)).1
  have hM : (capArrays T σ).M θ = R.M θ := funext fun x => jet_mass I (hz x) (mem_univ θ)
  have hD : (fun x => (capArrays T σ).dP θ x ((capArrays T σ).tau θ)) =
      fun x => R.dP θ x (R.tau θ) := funext fun x => by
    rw [InitialCap.Arrays.dP,InitialCap.Arrays.dP,hP,hτ]
  unfold InitialCap.Section.capFields
  rw [hD,hM,hd,hb,hζ,hU,hκ,hk,hχ,hn]

/-- The three cap rows of the branch at every larger comparison constant. -/
theorem branch_rows {p : Profiles} {a C η K : ℝ} (hC : CapBounds L.toLabelCharts p a C)
    (hK : max D Λ ≤ K) (ha : C*a ≤ K*η) :
    CapFields.Bounds (((L.branch H σ θ).enlarge hK).P₀ c) ((L.branch H σ θ).cap c) p η := by
  have hP (y : R₂) : (((L.branch H σ θ).enlarge hK).P₀ c).matrix y =
      (L.graphChart σ θ).sectionMatrix (0,(c,y)) := L.branch_plane H σ θ c y
  rw [L.branch_cap H σ θ c]
  exact (hC.sharp σ θ c _ hP).bounds rfl ha

end Curvature.Strategy.Provisional.PrefixLabels
