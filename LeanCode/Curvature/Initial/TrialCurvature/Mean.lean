import Curvature.Initial.TrialCurvature.Frame
import Curvature.Initial.TrialCurvature.Correction

/-!
# Differentiating the phase equation along a leaf

The lapse and k(N,N) are differentiated on a fixed slice. Agreement
on the entire horizontal plane is sufficient, even when the time is
one of the two ends of the graph.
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

variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (m : GraphMeasures.Data b g f dt)
local notation "p" => Φ f w
local notation "θ" => thetaSize P.cap g f dt
local notation "δ" => gradLength P.cap g f dt
local notation "A" => IncomingCoefficients.A g f
local notation "Z" => lowerOrder P.cap g k f dt
local notation "R" => forcing P.cap g k f dt

local notation "N" => Parabolic.Graph.normal g f

theorem k_diff (h : GraphExtension.Chart g k b c (plus f)) (x : Ambient) :
    DifferentiableAt ℝ (field k) x :=
  (contDiffOn_univ.mp (RicciCoordinates.field_regular h.prepared.tensor.contDiffOn)).differentiable
    (by simp) _

include h m

theorem k_entry (x : Ambient) (i j : Fin 3) : |k x i j| ≤ 36 * tensorLength g k x := by
  have hh := bilinear_bound h m x (field k x) (axis i) (axis j)
  rw [Sobolev.norm_axis,Sobolev.norm_axis,mul_one,mul_one] at hh
  rw [← RicciCoordinates.form_axis (k x) i j]
  exact hh

theorem k_partial (x : Ambient) (i j l : Fin 3) :
    |fderiv ℝ (fun y => k y j l) x (axis i)| ≤
      216 * derivativeLength g k x + 17496 * partialLength g x * tensorLength g k x := by
  have hd := k_diff h x
  have he : (fun y => k y j l) = fun y => field k y (axis j) (axis l) :=
    funext fun _ => (RicciCoordinates.form_axis _ j l).symm
  have ht := trilinear_bound h m hd (axis i) (axis j) (axis l)
  have hc := PrefixTilt.christ_le m x (axis i)
  have hb₁ := bilinear_bound h m x (field k x)
    (Chart.christoffel (field g) x (axis i) (axis j)) (axis l)
  have hb₂ := bilinear_bound h m x (field k x) (axis j)
    (Chart.christoffel (field g) x (axis i) (axis l))
  simp only [Sobolev.norm_axis,mul_one] at ht hb₁ hb₂
  have hu (z : Fin 3) : ‖Chart.christoffel (field g) x (axis i) (axis z)‖ ≤
      243 * partialLength g x := by simpa only [Sobolev.norm_axis,mul_one] using hc (axis z)
  have hk : 0 ≤ tensorLength g k x := Real.sqrt_nonneg _
  rw [he,(Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hd.hasFDerivAt _ ) _).fderiv]
  rw [Chart.formD_apply hd] at ht
  change |fderiv ℝ (field k) x (axis i) (axis j) (axis l)| ≤ _
  unfold tensorLength at hk
  unfold derivativeLength tensorLength
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hb₁).1,(abs_le.mp hb₁).2,
    (abs_le.mp hb₂).1,(abs_le.mp hb₂).2,mul_le_mul_of_nonneg_right (hu j) hk,
    mul_le_mul_of_nonneg_right (hu l) hk]

theorem k_jet (hw : w ∈ box b) (i : Fin 2) (j l : Fin 3) :
    Jet i w (fun z => k (Φ f z) j l) (36 * Z w) (108000 * R w) := by
  have hd : DifferentiableAt ℝ (fun x => k x j l) p :=
    (RicciCoordinates.coord j l).differentiableAt.comp p
      (h.prepared.tensor.differentiable (by simp) p)
  obtain ⟨_,_,hp,hk,_,_⟩ := lower_terms P.cap g k f dt w
  have hpk : partialLength g p * tensorLength g k p ≤ Z w ^ 2 := by
    rw [sq]
    exact mul_le_mul hp hk (Real.sqrt_nonneg _) (lower_nonneg ..)
  obtain ⟨_,hdK,_,_,_,hr⟩ := forcing_terms P.cap g k f dt w
  refine (pull_entry m hw i hd (k_entry h m p j l) (fun a => k_partial h m p a j l)).mono
    (by linarith only [hk]) ?_
  linarith only [hpk,hdK,hr,forcing_nonneg P.cap g k f dt w]

include he

theorem lapse_jet (hw : w ∈ box b) (i : Fin 2) :
    Jet i w (fun z => Continuity.a g f dt z - 1) 1 (12 * R w) := by
  have hd := ((LapseRecovery.smooth_deviation h).contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have hv : |LapseRecovery.deviation c g (plus f) p| ≤ 1 := by
    rw [LapseRecovery.deviation_at h he hw,abs_le]
    constructor <;> linarith [(m.lapse _ hw).1,(m.lapse _ hw).2]
  have hb (j : Fin 3) : |fderiv ℝ (LapseRecovery.deviation c g (plus f)) p (axis j)| ≤
      2 * R w := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ _ _).le_of_opNorm_le
      (LapseRecovery.ambient_bound h P he m hw) _).trans ?_
    rw [Sobolev.norm_axis,mul_one]
    exact mul_le_mul_of_nonneg_left (forcing_terms P.cap g k f dt w).2.2.2.1 (by norm_num)
  refine ((pull_entry m hw i hd hv hb).mono le_rfl (by linarith)).congr ?_
  exact fun y => LapseRecovery.deviation_at h he (show (w.1,y) ∈ box b from ⟨hw.1,trivial⟩)

theorem mean_jet
    (heq : ∀ z ∈ box b, mean g f z - form (k (Φ f z)) (N z) (N z) =
      1 - Continuity.a g f dt z)
    (hw : w ∈ box b) (i : Fin 2) :
    Jet i w (mean g f) (3 * Z w) (10000000 * R w) := by
  have hn := normal_jet h P he m hw i
  have hk := Jet.sum (Y := fun j z => ∑ l, k (Φ f z) j l * (N z j * N z l)) fun j =>
    Jet.sum (Y := fun l z => k (Φ f z) j l * (N z j * N z l)) fun l =>
      (k_jet h P m hw i j l).mul ((hn j).mul (hn l))
  have hi := (hk.sub (lapse_jet h P he m hw i)).congr (G := mean g f) fun y => by
    have hh := heq (w.1,y) ⟨hw.1,trivial⟩
    rw [RicciCoordinates.form_apply] at hh
    linarith only [hh]
  refine ⟨hi.diff,?_,hi.bound.trans ?_⟩
  · have hl := (lower_terms P.cap g k f dt w).2.1
    rw [← P.mean_eq (Local.of_radius h.prepared.toData) hw,Continuity.meanExt]
    refine (ConnectionTrace.sum_bound (fun j => (norm₂_entry (g p)
      (Continuity.thetaExt P.cap g f dt w) j j).trans hl)).trans_eq ?_
    push_cast
    rfl
  · push_cast
    linarith only [(forcing_terms P.cap g k f dt w).2.2.2.2.2,forcing_nonneg P.cap g k f dt w]

end Curvature.Initial.TrialCurvature
