import Curvature.Optical.ClosedData.Metric
import Curvature.Bel.Region
import Curvature.Connection.Connection.Forms
import Curvature.Sobolev.ScalarEnergy

/-!
# Provisional lapse data on a closed normal product

Definition `st:fm109-2:lapse-data`. All ambient derivatives on the
two caps use the full derivative within the original closed slab.
The connection entries are scalar functions in the prescribed
adapted frame. Spatial differentiation of these entries does not
introduce a tensor connection on their matrix indices.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace ChartSmooth)
open Chart (Form Lin)
open Sobolev (ScalarEnergy axis)
open scoped Sobolev.Homogeneous

set_option synthInstance.maxSize 1536

variable {s Λ η : ℝ}

abbrev slab (s : ℝ) : Set ChartPoint := ClosedData.cylinder 0 s ChartSpace

structure Fields (s : ℝ) where
  n : ChartPoint → ℝ
  g : ChartPoint → Form ChartSpace
  frame : ChartPoint → Basis (Fin 4) ℝ ChartPoint

namespace Fields

variable (B : Fields s)

def metric (z : ChartPoint) := ClosedData.productForm (B.n z) (B.g z)
def T (z : ChartPoint) : ChartPoint := ((B.n z)⁻¹,0)
def e (i : Fin 4) (z : ChartPoint) := B.frame z i

theorem metric_apply (z X Y : ChartPoint) :
    B.metric z X Y = -(B.n z)^2 * X.1 * Y.1 + B.g z X.2 Y.2 :=
  ClosedData.productForm_apply _ _ _ _

def Γ (z : ChartPoint) : Lin ChartPoint (Lin ChartPoint ChartPoint) :=
  (ContinuousLinearMap.compL ℝ ChartPoint (Lin ChartPoint ℝ) ChartPoint
    (B.metric z).inverse).comp (Chart.koszul (fderivWithin ℝ B.metric (slab s) z))

def curvature (z : ChartPoint) : Lin ChartPoint (Lin ChartPoint (Lin ChartPoint ChartPoint)) :=
  let A := fderivWithin ℝ B.Γ (slab s) z + Chart.composeGamma (B.Γ z)
  A - A.flip

def four (z X Y Z W : ChartPoint) := B.metric z (B.curvature z X Y W) Z

def k (z : ChartPoint) (X Y : ChartSpace) :=
  Bel.Region.second (slab s) B.metric B.T z (0,X) (0,Y)

def derivative (Y : ChartPoint → ChartPoint) (z : ChartPoint) : Lin ChartPoint ChartPoint :=
  fderivWithin ℝ Y (slab s) z + (B.Γ z).flip (Y z)

theorem derivative_eq (Y : ChartPoint → ChartPoint) (z X : ChartPoint) :
    B.derivative Y z X = Bel.Region.D (slab s) B.metric Y z X := rfl

def Aform (z : ChartPoint) : ChartPoint →ₗ[ℝ] Connection.Mat where
  toFun X := Matrix.of fun i j => (B.frame z).repr (B.derivative (B.e j) z X) i
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp

def A (i : Fin 4) (z : ChartPoint) := B.Aform z (B.e i z)

theorem derivative_frame (z X : ChartPoint) (j : Fin 4) :
    B.derivative (B.e j) z X = ∑ i, B.Aform z X i j • B.e i z :=
  ((B.frame z).sum_repr _).symm

def R (i : Fin 4 × Fin 4 × Fin 4 × Fin 4) (z : ChartPoint) :=
  B.four z (B.e i.1 z) (B.e i.2.1 z) (B.e i.2.2.1 z) (B.e i.2.2.2 z)

def spatial (i : Fin 3 × Fin 4 × Fin 4) (z : ChartPoint) :=
  B.A i.1.succ z i.2.1 i.2.2

def temporal (i : Fin 4 × Fin 4) (z : ChartPoint) := B.A 0 z i.1 i.2

variable {ι : Type*}

def d (U : ι → ChartPoint → ℝ) (i : Fin 3 × ι) (z : ChartPoint) :=
  fderivWithin ℝ (U i.2) (slab s) z (B.e i.1.succ z)

def dt (U : ι → ChartPoint → ℝ) (i : ι) (z : ChartPoint) :=
  fderivWithin ℝ (U i) (slab s) z (B.T z)

def density (z : ChartPoint) := √(Matrix.of fun i j : Fin 3 => B.g z (axis i) (axis j)).det

def leaf (t : ℝ) : Measure ChartSpace :=
  volume.withDensity fun x => ENNReal.ofReal (B.density (t,x))

def mixed [Fintype ι] (q p : ℝ≥0∞) (U : ι → ChartPoint → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (fun x => √(∑ i, U i (t,x) ^ 2)) p (B.leaf t)) q
    (volume.restrict (Icc 0 s))

def size : ℝ≥0∞ :=
  B.mixed ⊤ 2 B.R + B.mixed ⊤ 2 B.spatial + B.mixed ⊤ 2 (B.d B.spatial) +
    B.mixed ⊤ 4 B.temporal + B.mixed ⊤ 2 (B.d B.temporal) + B.mixed ⊤ 3 (B.d B.temporal) +
    B.mixed ⊤ (3/2) (B.d (B.d B.temporal)) + B.mixed 2 (42/13) (B.dt B.temporal) +
    B.mixed 2 (14/9) (B.d (B.dt B.temporal))

end Fields

/-- The clock speed and spatial metric have local smooth germs at
every point. Vacuum is the signed Ricci trace at the point itself.
The graph path fixes its value as a Lebesgue class at every time. -/
structure Data (s Λ η : ℝ) extends Fields s where
  time : s ∈ Ioc 0 1
  one : 1 ≤ Λ
  range : η ∈ Icc 0 1
  lapse : ∀ z ∈ slab s, n z ∈ Icc (1/2:ℝ) 1
  limit : ∀ t ∈ Icc 0 s, Tendsto (fun x => n (t,x)) (cocompact ChartSpace) (𝓝 1)
  smooth_n : ChartSmooth (slab s) n
  smooth_g : ChartSmooth (slab s) g
  symmetric : ∀ z ∈ slab s, ∀ X Y, g z X Y = g z Y X
  comparison : ∀ z ∈ slab s, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ g z v v ∧ g z v v ≤ Λ * ‖v‖^2
  ortho : ∀ z ∈ slab s, Observer.LorentzFrame (toFields.metric z).toBilinForm (frame z) 0
  adapted : ∀ z ∈ slab s, frame z 0 = toFields.T z
  smooth_e : ∀ i, ChartSmooth (slab s) (toFields.e i)
  vacuum : ∀ z ∈ slab s, ∀ X Y, ∑ i, Connection.sign i *
    toFields.four z (frame z i) X (frame z i) Y = 0
  maximal : ∀ z ∈ slab s, ∑ i : Fin 3,
    toFields.k z (frame z i.succ).2 (frame z i.succ).2 = 0
  graph : ∃ w : ℝ → ScalarEnergy, ContDiffOn ℝ 1 w (Icc 0 s) ∧
    ∀ t ∈ Icc 0 s, ⇑(ScalarEnergy.value (w t)) =ᵐ[volume] fun x => 1 - n (t,x)
  bound : toFields.size ≤ ENNReal.ofReal η

namespace Data
variable (B : Data s Λ η) {z : ChartPoint}

include B in
theorem unique : UniqueDiffOn ℝ (slab s) := ClosedData.unique B.time.1

theorem n_pos (hz : z ∈ slab s) : 0 < B.n z :=
  lt_of_lt_of_le (by norm_num) (B.lapse z hz).1

theorem positive (hz : z ∈ slab s) (v : ChartSpace) (hv : v ≠ 0) : 0 < B.g z v v :=
  (mul_pos (inv_pos.mpr (zero_lt_one.trans_le B.one))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (B.comparison z hz v).1

theorem normal (z X : ChartPoint) : B.metric z (B.T z) X = -B.n z * X.1 := by
  by_cases hn : B.n z = 0
  · simp [Fields.metric_apply,Fields.T,hn]
  rw [Fields.metric_apply,Fields.T]
  simp only [map_zero,zero_apply,add_zero]
  field_simp

theorem spatial_time (hz : z ∈ slab s) (i : Fin 3) : (B.e i.succ z).1 = 0 := by
  have hh : B.metric z (B.T z) (B.e i.succ z) = 0 := by
    rw [← B.adapted z hz]
    exact (B.ortho z hz 0 i.succ).trans (if_neg (Ne.symm (Fin.succ_ne_zero i)))
  rw [B.normal] at hh
  exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (B.n_pos hz).ne')

end Data
end Curvature.Optical.Lapse
