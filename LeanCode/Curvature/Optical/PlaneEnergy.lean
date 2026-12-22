import Curvature.Optical.Planar.Basic
import Curvature.Sharp.Frame.Density

/-!
# First screen energy on the transported plane

Definition `st:fm109-3:plane-energy`. Work directly with the
section metrics and the time connection in coordinates. No parallel
frame, frame estimate or bound on derivatives of the metric is needed.
The ray supremum includes both time caps.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical

open Sharp (X slab)
open Sharp.Frame (basis SlabField Smooth spatialGradient slabMeasure densityMeasure)
open Planar (Base strip)
open Heat.Plane (Comparable)

structure PlaneEnergy (K s : ℝ) where
  time : s ∈ Ioc 0 1
  P : ℝ → Comparable K
  metric : ContDiffOn ℝ ∞ (fun z : Base => (P z.1).g z.2) (strip s)
  n : Base → ℝ
  smooth : ContDiffOn ℝ ∞ n (strip s)
  lapse : ∀ z ∈ strip s, n z ∈ Icc (1/2:ℝ) 1
  A : Base → X →L[ℝ] X
  connection : ContDiffOn ℝ ∞ A (strip s)
  compatible : ∀ t ∈ Icc 0 s, ∀ x v w : X,
    HasDerivWithinAt (fun r => (P r).g x v w)
      ((P t).g x (A (t,x) v) w + (P t).g x v (A (t,x) w)) (Icc 0 s) t

namespace PlaneEnergy

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ}

def J (z : Base) := (H.P z.1).ρ z.2
def area (t : ℝ) := (H.P t).μ
def μ := slabMeasure s H.P
def ν := densityMeasure H.μ H.n

def L (u : Base → ℝ) (z : Base) :=
  (H.n z)⁻¹ * derivWithin (fun t => u (t,z.2)) (Icc 0 s) z.1

def vector (Y : Base → X) (z : Base) :=
  (H.n z)⁻¹ • (derivWithin (fun t => Y (t,z.2)) (Icc 0 s) z.1 + H.A z (Y z))

def Dt (F : SlabField 0 r) := SectionCurl.Dt (Icc 0 s) H.A F
def DL (F : SlabField 0 r) : SlabField 0 r := fun z => (H.n z)⁻¹ • H.Dt F z

def gradient (F : SlabField 0 r) : SlabField 0 (r+1) :=
  fun z => spatialGradient (H.P z.1) (fun x => F (z.1,x)) z.2

def flat (z : Base) : X ≃ₗ[ℝ] Dual ℝ X := (H.P z.1).riemannian.flat z.2

def length (F : SlabField 0 r) (z : Base) :=
  Tensor.metricNorm (H.flat z) (F z)

def cap (F : SlabField 0 r) (p : ℝ≥0∞) := eLpNorm (fun x => H.length F (0,x)) p (H.area 0)

def energy (m : Measure Base) (F : SlabField 0 r) :=
  eLpNorm (H.length F) 2 m + eLpNorm (H.length (H.gradient F)) 2 m +
    eLpNorm (H.length (H.DL F)) 2 m + H.cap F 2 + H.cap F 4

def E (F : SlabField 0 r) := H.energy H.ν F
def E₀ (F : SlabField 0 r) := H.energy H.μ F

def ray (F : SlabField 0 r) (x : X) := ⨆ t ∈ Icc 0 s, ENNReal.ofReal (H.length F (t,x))
def mixed (F : SlabField 0 r) (p : ℝ≥0∞) := eLpNorm (H.ray F) p volume

theorem scalar (F : SlabField 0 0) (z : Base) :
    Tensor.scalarEquiv X (H.DL F z) = H.L (fun y => Tensor.scalarEquiv X (F y)) z := by
  rw [DL,map_smul,Dt,SectionCurl.Dt_scalar,smul_eq_mul]
  rfl

theorem spatial_scalar (F : SlabField 0 0) (z : Base) (v : X) :
    Tensor.scalarEquiv X (Tensor.insert 0 v (H.gradient F z)) =
      fderiv ℝ (fun x => Tensor.scalarEquiv X (F (z.1,x))) z.2 v := by
  rw [gradient,Sharp.Frame.spatial_insert,← Tensor.scalar_component basis _ Fin.elim0 Fin.elim0]
  have he := congrArg (fun M => M Fin.elim0 Fin.elim0)
    (Sharp.Frame.Spatial.spatial_array (H.P z.1) (fun x => F (z.1,x)) z.2 v)
  simpa only [Sharp.Frame.Spatial.array,Sharp.Frame.Spatial.directional,Matrix.of_apply,
    Tensor.covar_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,add_zero,sub_zero,
    Tensor.scalar_component] using he

theorem inverse_smooth (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Base => ((H.P z.1).matrix z.2)⁻¹ i j) (strip s) := by
  have he (a b : Fin 2) :
      ContDiffOn ℝ ∞ (fun z : Base => (H.P z.1).matrix z.2 a b) (strip s) :=
    (H.metric.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hd : ContDiffOn ℝ ∞ (fun z : Base => ((H.P z.1).matrix z.2).det) (strip s) := by
    simp only [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  refine (hd.inv (fun z _ => ((H.P z.1).det_pos z.2).ne')).mul ?_
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact he 1 1
  · exact (he 0 1).neg
  · exact (he 1 0).neg
  · exact he 0 0

theorem length_continuous {F : SlabField 0 r} (hf : Smooth s F) :
    ContinuousOn (H.length F) (strip s) := by
  have h (z : Base) : H.length F z = Real.sqrt
      (∑ i : Tensor.Index (Fin 2) 0 r, ∑ j : Tensor.Index (Fin 2) 0 r,
        Tensor.components basis 0 r (F z) i * Tensor.components basis 0 r (F z) j *
          ∏ a, ((H.P z.1).matrix z.2)⁻¹ (i.2 a) (j.2 a)) := by
    have hs : ∀ v w, H.flat z v w = H.flat z w v := (H.P z.1).symm z.2
    rw [length,Tensor.metricNorm,Tensor.metricPair_components basis (H.flat z) hs]
    simp only [Finset.univ_eq_empty (α := Fin 0),Finset.prod_empty,one_mul]
    have hb (i : Fin 2) : basis i = Sobolev.axis i := by simp [basis,Sobolev.axis]
    have hm : Matrix.of (fun i j => H.flat z (basis i) (basis j)) = (H.P z.1).matrix z.2 := by
      ext i j
      rw [Matrix.of_apply,hb,hb]
      rfl
    rw [hm]
  rw [funext h]
  refine ContinuousOn.sqrt (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_)
  exact ((hf i.1 i.2).continuousOn.mul (hf j.1 j.2).continuousOn).mul
    (continuousOn_finsetProd _ fun _ _ => (H.inverse_smooth _ _).continuousOn)

theorem measurable_ray {F : SlabField 0 r} (hf : Smooth s F) : Measurable (H.ray F) :=
  Sharp.Frame.measurable_timeSup H.time.1 (H.length_continuous hf)

end PlaneEnergy
end Curvature.Optical
