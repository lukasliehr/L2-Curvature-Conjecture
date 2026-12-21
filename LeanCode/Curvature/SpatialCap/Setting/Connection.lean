import Curvature.SpatialCap.Setting.Basic
import Curvature.Bel.Region.Extension
import Mathlib.Analysis.Calculus.VectorField

/-!
# Connection coefficients in the reference frame

Definition 128.1 (`st:spatial-cap:setting`), (C2) and (C9). Both
components of the connection are computed from the same frame and
the same metric. The derivative within the full cylinder gives the
value of every smooth germ even at a time boundary.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

namespace Cylinder

variable {p : Parameters} (C : Cylinder p) {z : ChartPoint}

def Γ (z u v : ChartPoint) := Bel.Region.connection p.K C.g z u v

def D (i j : Fin 4) (z : ChartPoint) : ChartPoint :=
  fderivWithin ℝ (C.e j) p.K z (C.e i z) + C.Γ z (C.e i z) (C.e j z)

def A (i : Fin 4) (z : ChartPoint) : Connection.Mat :=
  Matrix.of fun j k => (C.frame z).repr (C.D i k z) j

def a (i : Fin 3) (z : ChartPoint) := C.A 0 z 0 i.succ
def q (j i : Fin 3) (z : ChartPoint) := C.A 0 z j.succ i.succ
def k (i j : Fin 3) (z : ChartPoint) := -C.A i.succ z 0 j.succ

def length (z : ChartPoint) : ℝ :=
  √(∑ i, ∑ j, ∑ l, C.A i z j l ^ 2)

def Small : Prop :=
  ∀ s ∈ times, eLpNorm (fun x => C.length (s,x)) 6
    ((C.μ s).restrict (ball (0:X) p.R₂)) ≤ ENNReal.ofReal p.η

theorem coord (hz : z ∈ p.K) (v : ChartPoint) (i : Fin 4) :
    (C.frame z).repr v i = Connection.sign i * C.g z v (C.e i z) := by
  have he : C.g z v (C.e i z) = (C.frame z).repr v i * Connection.sign i := by
    have hg (j : Fin 4) : C.g z (C.frame z j) (C.e i z) =
        if j = i then Connection.sign j else 0 := C.gram hz j i
    conv_lhs => rw [← (C.frame z).sum_repr v]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hg,
      mul_ite,mul_zero,Fintype.sum_ite_eq']
  rw [he,mul_left_comm,Connection.sign_mul,mul_one]

theorem entry (hz : z ∈ p.K) (i j l : Fin 4) :
    C.A i z j l = Connection.sign j * C.g z (C.D i l z) (C.e j z) :=
  C.coord hz _ j

theorem derivative_frame (i j : Fin 4) (z : ChartPoint) :
    C.D i j z = ∑ l, C.A i z l j • C.e l z := ((C.frame z).sum_repr _).symm

theorem gamma_eq {U : Set ChartPoint} {G : ChartPoint → Chart.Form ChartPoint}
    (hz : z ∈ p.K) (hu : z ∈ U) (hG : Chart.IsMetricOn G U) (he : EqOn G C.g (slab ∩ U)) :
    fderivWithin ℝ C.g p.K z = fderiv ℝ G z ∧
      ∀ v w, C.Γ z v w = Chart.christoffel G z v w := by
  have hd := ChartSmooth.derivative_eq (f := C.g) p.unique hG.isOpen hG.smooth
    (he.mono (inter_subset_inter_left _ p.subset)) hz hu
  refine ⟨hd,fun v w => ?_⟩
  rw [Γ,Bel.Region.connection,hd,← he ⟨p.subset hz,hu⟩,Chart.christoffel_apply]

theorem torsion (hz : z ∈ p.K) (i j : Fin 4) :
    C.D i j z - C.D j i z = VectorField.lieBracketWithin ℝ (C.e i) (C.e j) p.K z := by
  obtain ⟨_,G,hu,hG,he,_⟩ := C.metric _ (p.subset hz)
  have hh := (C.gamma_eq hz hu hG he).2
  rw [D,D,hh,hh,hG.christoffel_symm hu (C.e i z),add_sub_add_right_eq_sub]
  rfl

theorem compatible (hz : z ∈ p.K) (i j l : Fin 4) :
    C.g z (C.D i j z) (C.e l z) + C.g z (C.e j z) (C.D i l z) = 0 := by
  have hD := p.unique z hz
  have hd := (C.smoothg.smoothOn.mono p.subset).differentiableOn (by simp) _ hz
  have ht (m) : DifferentiableWithinAt ℝ (C.e m) p.K z :=
    (C.smooth m).smoothOn.differentiableOn (by simp) _ hz
  have hc : EqOn (fun y => C.g y (C.e j y) (C.e l y))
      (fun _ => if j = l then Connection.sign j else 0) p.K :=
    fun _ hy => C.gram hy j l
  have hx := fderivWithin_congr (𝕜 := ℝ) hc (hc hz)
  rw [fderivWithin_const_apply,fderivWithin_clm_apply hD (hd.clm_apply (ht j)) (ht l),
    fderivWithin_clm_apply hD hd (ht j)] at hx
  have hx' := DFunLike.congr_fun hx (C.e i z)
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply] at hx'
  obtain ⟨_,G,hu,hG,he,_⟩ := C.metric _ (p.subset hz)
  obtain ⟨h₁,h₂⟩ := C.gamma_eq hz hu hG he
  rw [h₁,hG.compatible hu,he ⟨p.subset hz,hu⟩] at hx'
  rw [D,D,h₂,h₂,map_add (C.g z),add_apply,map_add]
  linarith only [hx']

theorem skew (hz : z ∈ p.K) (i j l : Fin 4) :
    Connection.sign j * C.A i z j l + Connection.sign l * C.A i z l j = 0 := by
  rw [C.entry hz,C.entry hz,← mul_assoc,← mul_assoc,Connection.sign_mul,Connection.sign_mul,
    one_mul,one_mul,C.symm (p.subset hz) (C.D i j z)]
  exact C.compatible hz i l j

theorem normal_entry (hz : z ∈ p.K) (i : Fin 4) (j : Fin 3) :
    C.A i z j.succ 0 = C.A i z 0 j.succ ∧ C.A i z 0 0 = 0 := by
  have h := C.skew hz i j.succ 0
  have h' := C.skew hz i 0 0
  simp only [Connection.sign_zero,Connection.sign_succ] at h h'
  constructor <;> linarith

end Cylinder
end Curvature.SpatialCap
