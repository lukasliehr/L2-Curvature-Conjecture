import Curvature.LowReference.Export.Potential
import Curvature.LowReference.FramedReference.Reference

/-!
# The export of a selected product

Definition `st:fd180-6:export`. Let R be a selected product of length one and `q = ±1`. On the same
spacetime with the same metric the export has the clock `τ = qs` on `J_q = q[0,1]`, the full leaves
with their charts and inclusions, the future `T^q = qT`, the frame `e_μ^q = s_μ e_μ`, the potential
`B_l^q = Q B_l Q` and the labels x of the cap at zero. Its product is `X(qτ,x)`. The record contains
the proofs that it is a maximal slab over `J_q` for the clock minus the lower end of `J_q` and a
reference slab with the product started at `min J_q`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Export
open Harmonic (X)
open Initial.Annulus (Parameters)
open Registration (Change UnitSlab)
open Registration.UnitTime (domain left right sign zero)
open Restart.GraphSlab (interval)
open Temporal (Leaf inclusion)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} (R : SelectedProduct.{u} N D 1) (b : Bool)

/-- The forward member is a maximal slab over `[0,1]` with its clock s. -/
theorem forward_maximal :
    MaximalSlab R.g (interval R.positive).toDomain R.t 0 1 R.slab.o := R.slab.maximal

/-- The change of the clock from s to `τ = qs`. -/
def toExport : Change (interval R.positive).toDomain (domain b) := exchange b R.positive

/-- The clock `τ = qs`. -/
abbrev signedClock : R.M → ℝ := (R.toExport b).clock R.t

theorem signedClock_apply (q : R.M) : R.signedClock b q = sign b * R.t q := rfl

/-- The slab of the forward member in the clock `τ`. -/
theorem export_maximal :
    letI := (R.toExport b).charts (t := R.t)
    letI := (R.toExport b).manifold (t := R.t)
    MaximalSlab R.g (domain b) (R.signedClock b) (left b) (right b)
      ((R.toExport b).space R.forward_maximal.space).slab.orientation :=
  changed R.forward_maximal (R.toExport b) rfl

/-- `e₀^q = qT` is the future normal of the clock `τ`. -/
theorem export_first (q : R.M) :
    signedFrame R.framed.frame b q 0 = normal A₄ R.g (R.signedClock b) q :=
  (signedFrame_apply R.framed.frame b q 0).trans ((congrArg (sign b • ·) (R.framed.first q)).trans
    ((R.toExport b).normal_eq R.forward_maximal.space.slab.clock q).symm)

/-- The adapted frame `e_μ^q` with the clock `τ` and the future `qT`. -/
def exportSetting : Connection.Setting A₄ R.g (R.signedClock b) :=
  letI := (R.toExport b).charts (t := R.t)
  letI := (R.toExport b).manifold (t := R.t)
  (R.export_maximal b).toSetting (signedFrame R.framed.frame b)
    (signedFrame_orthonormal b R.framed.orthonormal) (R.export_first b)
    (signedFrame_smooth b R.framed.smooth_frame)

/-- `e_μ^q = s_μ e_μ`. -/
theorem exportSetting_frame (μ : Fin 4) (q : R.M) :
    (R.exportSetting b).e μ q = frameSign b μ • R.slab.setting.e μ q :=
  signedFrame_apply R.framed.frame b q μ

/-- The spatial frame is unchanged, so the Coulomb condition holds. -/
theorem exportSetting_coulomb : (R.exportSetting b).Coulomb :=
  (coulomb_sign (R.exportSetting_frame b) (frameSign_succ b)).mpr R.framed.coulomb

/-- The smooth mixed potential of the forward member. -/
def forwardPotential : Cartan.Potential A₄ R.M := raised R.potential.smooth

/-- The labels of the cap at time zero. -/
theorem export_physical :
    letI := (R.toExport b).charts (t := R.t)
    letI := (R.toExport b).manifold (t := R.t)
    Registration.Physical A₄ R.g (domain b) (R.signedClock b) ((R.toExport b).labels R.F)
      (left b) (right b) D.space.datum.g :=
  (R.toExport b).physical (Strategy.NormalGraph.development_physical R.development rfl) rfl

/-- **Definition** `st:fd180-6:export`. -/
def exported : UnitSlab.{u} b where
  M := R.M
  g := R.g
  τ := R.signedClock b
  leafCharts := (R.toExport b).charts (t := R.t)
  leafSmooth := (R.toExport b).manifold (t := R.t)
  C := R.exportSetting b
  slab := R.export_maximal b
  cartan := by
    letI := (R.toExport b).charts (t := R.t)
    letI := (R.toExport b).manifold (t := R.t)
    refine Cartan.ReferenceSlab.of_maximalSlab (R.export_maximal b) ?_ (fun q => ?_) _ _ _ _
      (R.exportSetting_coulomb b)
    · cases b <;> norm_num [Registration.UnitTime.first,left,right]
    · exact ((R.toExport b).lapse_eq R.forward_maximal.space.slab.clock q).trans_le (R.lapse_le q)
  potential := signedPotential b R.forwardPotential
  ι :=
    letI := (R.toExport b).charts (t := R.t)
    letI := (R.toExport b).manifold (t := R.t)
    (R.export_physical b).slice (zero b)

end SelectedProduct

end Curvature.LowReference.Selected
