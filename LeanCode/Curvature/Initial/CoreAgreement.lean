import Curvature.Initial.CoreAgreement.Entries

/-!
# Core identification and first-order bounds for the graph fields

For `st:fd089-2:selected-graphs`, the auxiliary and physical
identifications hold for the same cutoff input and the same phase.
All component estimates use Euclidean volume on the open core and
the true global spatial gradients of the three angular arrays.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}
open scoped ENNReal
open ForcedStrip
open ForcedStrip.Norms (stripLp stripSup magnitude leafLp mixedH leafH)
open SelectedCartesian (inner FirstBounds)
open Continuity (dV length)

variable {C B K : ℝ} {q : ℝ≥0∞}

open SelectedCartesian (da dN dTheta da_smooth dN_smooth dTheta_smooth)

private theorem matched {ι : Type} [Fintype ι] (hc : Fintype.card ι ≤ 18)
    {V W : Ambient → EuclideanSpace ℝ ι} (hV : ContDiff ℝ ∞ V) (he : EqOn V W core)
    (hp : 0 ≤ ε) (hv : ∀ i, Via (fun x => W x i) (entryCost CL) ε)
    (hd : ∀ (j : Fin 3) i, Via (fun x => fderiv ℝ (fun y => W y i) x (axis j))
      (entryCost CL) ε) :
    FirstBounds inner V (constant CL) ε := by
  have hn := zero_le_one.trans (entry_one CL)
  have he' (i : ι) : EqOn (fun x => W x i) (fun x => V x i) core :=
    fun _ hx => congrArg (fun y : EuclideanSpace ℝ ι => y i) (he hx).symm
  have ha (j : Fin 3) (i : ι) : EqOn
      (fun x => fderiv ℝ (fun y => W y i) x (axis j))
      (fun x => fderiv ℝ (fun y => V y i) x (axis j)) core :=
    fun _ hx => DFunLike.congr_fun ((germ (he' i) hx).fderiv_eq (𝕜 := ℝ)) _
  refine (Via.components hV hn hp (fun i => (hv i).congr (he' i))
    (fun j i => (hd j i).congr (ha j i))).enlarge hp ?_
  rw [← mul_assoc,constant]
  have hc' : (Fintype.card ι : ℝ) ≤ 18 := by exact_mod_cast hc
  exact mul_le_mul_of_nonneg_right (by linarith only [hc']) hn

namespace Match
variable (m : Match g F r)
include m

variable (H : Datum τ CL ε g k F) (hs : ε ≤ First.threshold CL) (w : Sphere)
include H hs

theorem lapse_bounds : FirstBounds inner (SelectedCartesian.da r w) (constant CL) ε :=
  matched (by decide) (da_smooth r w) (m.da H w) H.ambient.positive.le
    (fun i => lapse_value H hs (m.inside w) (direction w i))
    (fun a i => lapse_partial H hs (m.inside w) (direction w i) a)

theorem normal_bounds : FirstBounds inner (SelectedCartesian.dN r w) (constant CL) ε :=
  matched (by decide) (dN_smooth r w) (m.dN H w) H.ambient.positive.le
    (fun i => normal_value H hs (m.inside w) (direction w i.1) i.2)
    (fun a i => normal_partial H hs (m.inside w) (direction w i.1) a i.2)

theorem shape_bounds : FirstBounds inner (SelectedCartesian.dTheta r w) (constant CL) ε :=
  matched (by decide) (dTheta_smooth r w) (m.dTheta H w) H.ambient.positive.le
    (fun i => shape_value H hs (m.inside w) (direction w i.1) i.2.1 i.2.2)
    (fun a i => shape_partial H hs (m.inside w) (direction w i.1) a i.2.1 i.2.2)

theorem bounds :
    FirstBounds inner (SelectedCartesian.da r w) (constant CL) ε ∧
    FirstBounds inner (SelectedCartesian.dN r w) (constant CL) ε ∧
    FirstBounds inner (SelectedCartesian.dTheta r w) (constant CL) ε :=
  ⟨m.lapse_bounds H hs w,m.normal_bounds H hs w,m.shape_bounds H hs w⟩

end Match
end Curvature.Initial.CoreAgreement
