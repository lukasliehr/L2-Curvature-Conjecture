import Curvature.ScalarRegion.CutData.Basic
import Curvature.Connection.Setting.Basic
import Curvature.Analysis.MatrixEstimates
import Curvature.Sobolev.Coordinates

/-!
# Reference cylinder with both time faces

Definition 128.1 (`st:spatial-cap:setting`), (C1)–(C2) and the metric
comparisons in (C7). The coordinate time axis can have arbitrary
shift. Vacuum is imposed only at points of the closed slab, without
imposing a field equation on the other side of a time face.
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

def times := Icc (-1:ℝ) 0
def slab : Set ChartPoint := times ×ˢ univ

theorem slab_unique : UniqueDiffOn ℝ slab :=
  (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0)).prod uniqueDiffOn_univ

structure Parameters where
  η : ℝ
  Λ : ℝ
  R₁ : ℝ
  RU : ℝ
  RV : ℝ
  R₂ : ℝ
  cb : ℝ
  ℓ : ℝ
  size : η ∈ Ioc 0 1
  one_le : 1 ≤ Λ
  pos : 0 < R₁
  inner : R₁ < RU
  outer : RU < RV
  margin : RV < R₂
  speed : 0 < cb
  length : ℓ ∈ Ioc 0 (1/4)
  remains : 0 < R₁ - cb*(0+ℓ)

namespace Parameters
variable (p : Parameters)

def K : Set ChartPoint := times ×ˢ ball 0 p.R₂
def window : Set ℝ := Icc (-p.ℓ) 0
def R (t : ℝ) := p.R₁ - p.cb*(t+p.ℓ)

theorem Λ_pos : 0 < p.Λ := zero_lt_one.trans_le p.one_le
theorem radius_pos : 0 < p.R₂ := ((p.pos.trans p.inner).trans p.outer).trans p.margin
theorem unique : UniqueDiffOn ℝ p.K :=
  (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0)).prod isOpen_ball.uniqueDiffOn
theorem measurable : MeasurableSet p.K := measurableSet_Icc.prod measurableSet_ball
theorem subset : p.K ⊆ slab := fun _ hz => ⟨hz.1,trivial⟩
theorem window_subset : p.window ⊆ times :=
  Icc_subset_Icc (by linarith [p.length.2]) le_rfl

theorem radius {t : ℝ} (ht : t ∈ p.window) : p.R 0 ≤ p.R t ∧ p.R t ≤ p.R₁ := by
  constructor
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_left ht.2 _) p.speed.le) _
  · exact sub_le_self _ (mul_nonneg p.speed.le (neg_le_iff_add_nonneg.mp ht.1))

theorem radius_lower {t : ℝ} (ht : t ∈ p.window) : 0 < p.R t :=
  p.remains.trans_le (p.radius ht).1

end Parameters

/-- Two-sided comparison of a coordinate metric with Euclidean length. -/
def Comparable (Λ : ℝ) (G : Chart.Form X) : Prop :=
  ∀ v, Λ⁻¹ * ‖v‖^2 ≤ G v v ∧ G v v ≤ Λ * ‖v‖^2

/-- Smooth reference fields on the full slab, with an adapted frame
and lapse on the working cylinder. The time orientation is recorded
by a smooth future timelike vector field. -/
structure Cylinder (p : Parameters) where
  g : ChartPoint → Chart.Form ChartPoint
  metric : ∀ z ∈ slab, ∃ U G, z ∈ U ∧ Chart.IsMetricOn G U ∧
    EqOn G g (slab ∩ U) ∧ Chart.ricci G z = 0
  lorentz : ∀ z ∈ slab, ∃ b : Basis (Fin 4) ℝ ChartPoint,
    Observer.LorentzFrame (g z).toBilinForm b 0
  future : ChartPoint → ChartPoint
  future_smooth : ChartSmooth slab future
  future_timelike : ∀ z ∈ slab, g z (future z) (future z) < 0
  n : ChartPoint → ℝ
  n_smooth : ChartSmooth p.K n
  lapse : ∀ z ∈ p.K, n z ∈ Icc (1/2) 1
  frame : ChartPoint → Basis (Fin 4) ℝ ChartPoint
  orthonormal : ∀ z ∈ p.K, Observer.LorentzFrame (g z).toBilinForm (frame z) 0
  smooth : ∀ i, ChartSmooth p.K (fun z => frame z i)
  normal : ∀ z ∈ p.K, ∀ v, g z (frame z 0) v = -n z * v.1
  oriented : ∀ z ∈ p.K, g z (frame z 0) (future z) < 0
  comparison : ∀ z ∈ slab, Comparable p.Λ (pullForm (column 0) (g z))
  shift_bound : ∀ z ∈ p.K, let β := timeAxis - n z • frame z 0
    √(g z β β) ≤ p.Λ

namespace Cylinder

variable {p : Parameters} (C : Cylinder p) {z : ChartPoint}

def e (i : Fin 4) (z : ChartPoint) := C.frame z i
abbrev T := C.e 0
def β (z : ChartPoint) := timeAxis - C.n z • C.T z

def slice (z : ChartPoint) := pullForm (column 0) (C.g z)
def ρ (z : ChartPoint) := areaWeight (C.g z) 0
def μ (s : ℝ) : Measure X :=
  volume.withDensity fun x => ENNReal.ofReal (C.ρ (s,x))
def dV : Measure ChartPoint :=
  (volume.restrict p.K).withDensity fun z => ENNReal.ofReal (C.n z * C.ρ z)

theorem smoothg : ChartSmooth slab C.g := by
  intro z hz
  obtain ⟨U,G,hu,hG,he,_⟩ := C.metric _ hz
  exact ⟨G,U,hG.isOpen,hu,hG.smooth,he⟩

theorem symm (hz : z ∈ slab) (v w : ChartPoint) : C.g z v w = C.g z w v := by
  obtain ⟨U,G,hu,hG,he,_⟩ := C.metric _ hz
  rw [← he ⟨hz,hu⟩,hG.symm z hu]

theorem gram (hz : z ∈ p.K) (i j : Fin 4) :
    C.g z (C.e i z) (C.e j z) = if i = j then Connection.sign i else 0 :=
  C.orthonormal z hz i j

theorem unit (hz : z ∈ p.K) : C.g z (C.T z) (C.T z) = -1 := by
  simpa only [if_true,Connection.sign_zero] using C.gram hz 0 0

theorem lapse_pos (hz : z ∈ p.K) : 0 < C.n z := lt_of_lt_of_le (by norm_num) (C.lapse _ hz).1

theorem spatial_iff (hz : z ∈ p.K) (v : ChartPoint) :
    C.g z (C.T z) v = 0 ↔ v.1 = 0 := by
  rw [T,e,C.normal z hz]
  simp [(C.lapse_pos hz).ne']

theorem spatial (hz : z ∈ p.K) (i : Fin 3) : (C.e i.succ z).1 = 0 := by
  apply (C.spatial_iff hz _).mp
  simp [T,C.gram hz,Ne.symm (Fin.succ_ne_zero i)]

theorem shift (hz : z ∈ p.K) :
    timeAxis = C.n z • C.T z + C.β z ∧ (C.β z).1 = 0 ∧
      √(C.g z (C.β z) (C.β z)) ≤ p.Λ := by
  refine ⟨by rw [β,add_sub_cancel],(C.spatial_iff hz _).mp ?_,C.shift_bound _ hz⟩
  rw [β,map_sub,map_smul,smul_eq_mul,C.unit hz,T,e,C.normal z hz]
  simp

end Cylinder
end Curvature.SpatialCap
