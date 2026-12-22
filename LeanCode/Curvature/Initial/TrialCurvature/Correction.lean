import Curvature.Initial.TrialCurvature.Graph

/-!
# The Christoffel correction and inverse leaf metric

The correction is the graph conormal on the ambient Christoffel
symbol evaluated on two graph vectors. Each differentiated term
has either a second metric derivative or two first-order factors.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Parabolic.Graph (q)
open RicciCoordinates (Γ)
variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (m : GraphMeasures.Data b g f dt)
local notation "p" => Φ f w
local notation "θ" => thetaSize P.cap g f dt
local notation "δ" => gradLength P.cap g f dt
local notation "A" => IncomingCoefficients.A g f
local notation "Z" => lowerOrder P.cap g k f dt
local notation "R" => forcing P.cap g k f dt

theorem correction_eq (g : Field) (f : Label → ℝ) (w : Label) (j r : Fin 2) :
    correction g f w j r =
      ∑ l, q (slope f w) l * (∑ a, ∑ e, Γ g l a e (Φ f w) * graphVector f w j a * graphVector f w r e) := by
  rw [correction,Parabolic.Graph.C,Matrix.of_apply,real_inner_comm,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rfl

include h m in
theorem correction_jet (hw : w ∈ box b) (i j r : Fin 2) :
    Jet i w (fun z => correction g f z j r) (2000 * Z w) (5000000 * R w) := by
  have hc := Jet.sum (Y := fun l z => q (slope f z) l *
      (∑ a, ∑ e, Γ g l a e (Φ f z) * graphVector f z j a * graphVector f z r e))
    fun l => (conormal_jet h P m hw i l).mul
      (Jet.sum (Y := fun a z => ∑ e, Γ g l a e (Φ f z) * graphVector f z j a * graphVector f z r e)
        fun a => Jet.sum (Y := fun e z =>
          Γ g l a e (Φ f z) * graphVector f z j a * graphVector f z r e)
          fun e => ((connection_jet m P.cap k hw i l a e).mul
            (tangent_jet h P m hw i j a)).mul (tangent_jet h P m hw i r e))
  have hj := hc.congr (G := fun z => correction g f z j r)
    (fun y => (correction_eq _ _ _ _ _).symm)
  refine hj.mono ?_ ?_ <;> push_cast
  · linarith only [lower_nonneg P.cap g k f dt w]
  linarith only [(forcing_terms P.cap g k f dt w).2.2.2.2.2,forcing_nonneg P.cap g k f dt w]

include m

theorem inverse_smooth (hw : w ∈ box b) : ContDiff ℝ ∞ (fun y => (metric g f (w.1,y))⁻¹) :=
  contDiffOn_univ.mp (MatrixBounds.smooth_inverse
    (F := fun y => metric g f (w.1,y))
    (ConnectionTrace.smooth (w := w) m.metric (m.spatial hw.1)).contDiffOn
    (fun _ _ => (Parabolic.Graph.gamma_positive (m.definite _) _).det_pos.ne'))

theorem inv_entry (hw : w ∈ box b) (j r : Fin 2) : |(metric g f w)⁻¹ j r| ≤ 2 :=
  (ConnectionTrace.matrix_entry _ _ _).trans (ConnectionTrace.inv_bound
    (Parabolic.Graph.gamma_positive (m.definite _) _) (fun v => (m.metric_bounds _ hw v).1))

theorem A_jet (c : ℝ) (k : Field) (hw : w ∈ box b) (i j r : Fin 2) :
    Jet i w (fun z => A z j r) ‖A w‖ (lowerOrder c g k f dt w) := by
  have hh : DifferentiableAt ℝ (fun y => A (w.1,y)) w.2 :=
    (((inverse_smooth m hw).sub contDiff_const).differentiable (by simp)) w.2
  have hd := (RicciCoordinates.coord j r).differentiableAt.comp w.2 hh
  refine ⟨hd,(ConnectionTrace.matrix_entry _ _ _).trans (opNorm_le_frobenius _),?_⟩
  have hc := (lower_terms c g k f dt w).2.2.2.2.2
  have he : |RicciCoordinates.part i (fun y => A (w.1,y)) w.2 j r| ≤
      IncomingCoefficients.change g f w :=
    ((ConnectionTrace.matrix_entry _ _ _).trans (opNorm_le_frobenius _)).trans
      (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun l =>
        ‖RicciCoordinates.grad (fun y => A (w.1,y)) w.2 l‖^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _)))
  rw [← RicciCoordinates.part_coord hh] at he
  erw [spatial,hd.lineDeriv_eq_fderiv]
  exact he.trans hc

theorem inverse_jet (c : ℝ) (k : Field) (hw : w ∈ box b) (i j r : Fin 2) :
    Jet i w (fun z => (metric g f z)⁻¹ j r) 2 (lowerOrder c g k f dt w) := by
  have hh := ((A_jet m c k hw i j r).add (Jet.const i w ((1:Mat 2) j r))).congr
    (G := fun z => (metric g f z)⁻¹ j r)
    (fun y => by rw [IncomingCoefficients.A,Matrix.sub_apply,sub_add_cancel])
  exact ⟨hh.diff,inv_entry m hw _ _,hh.bound.trans_eq (add_zero _)⟩

end Curvature.Initial.TrialCurvature
