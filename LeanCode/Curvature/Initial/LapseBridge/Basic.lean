import Curvature.Initial.TrialPrefix
import Curvature.Initial.BranchEnergy
import Curvature.Initial.PrefixLevels
import Curvature.Initial.Structure.NormalLapse
import Curvature.Initial.Structure.Reduction

/-!
# One open graph for the differentiated lapse

For `st:fd069-2:differentiated` use the same increasing extension
for the phase, all spatial and temporal jets, and the tensor sources.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Real InnerProductSpace Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LapseBridge
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed slope strip labels)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming)
open Local (rotate)
open BranchEnergy (Scalar spatial)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

abbrev g (_ : TrialPrefix C ε g₀ k₀ Q u b d) := rotate Q g₀
abbrev k (_ : TrialPrefix C ε g₀ k₀ Q u b d) := rotate Q k₀
abbrev f (_ : TrialPrefix C ε g₀ k₀ Q u b d) := GraphExtension.plus u.solution.f

def c := b + (GraphExtension.rotated H.chart.orthogonal H.prepared u H.flat H.interval H.before).choose

theorem geometry :
    GraphExtension.Geometry b (c H) (g H) (k H) u.solution.f u.solution.dt :=
  (GraphExtension.rotated H.chart.orthogonal H.prepared u H.flat H.interval H.before).choose_spec.2.2.1

theorem chart : GraphExtension.Chart (g H) (k H) b (c H) (f H) := (geometry H).chart

theorem smoothData : Local.SmoothData (g H) (k H) := Local.of_radius (chart H).prepared.toData

abbrev U := GraphExtension.U (c H) (f H)
abbrev domain := strip (Iio (c H))
abbrev ambient := Local.ambient (g H)
abbrev tensor := Local.ambient (k H)
abbrev phase := GraphExtension.time (c H) (f H)

theorem levels : LocalLevels.Data (ambient H) (U H) (phase H) :=
  PrefixLevels.data (chart H).rising (smoothData H)

theorem k_regular : Tensor.RegularOn (finBasis ℝ Ambient) ∞ (Tensor.ofFormField (tensor H)) (U H) :=
  Optical.regular_mono (PrefixLevels.k_regular (smoothData H)) (subset_univ _)

theorem smooth_T : Tensor.RegularOn (finBasis ℝ Ambient) ∞
    ((levels H).sourceTensor (tensor H)) (U H) :=
  (levels H).sourceTensor_smooth (tensor H) (k_regular H)

def X (s : ℝ) (y : Plane) := Φ (f H) (s,y)
def Xj (j : Fin 2) (s : ℝ) (y : Plane) := Parabolic.Graph.X (slope (f H) (s,y)) j
def Z (j : Fin 2) : TangentField Ambient Ambient :=
  fun x => Parabolic.Graph.X (slope (f H) (labels (Iio (c H)) (f H) x)) j
abbrev N := LocalLevels.normal (ambient H) (phase H)
abbrev T := (levels H).combined (tensor H)

def time (v : Scalar) (s : ℝ) (y : Plane) := deriv (fun t => v t y) s

def a : Scalar := fun s y => Continuity.a (g H) (f H) (speed (f H)) (s,y)
def ρ : Scalar := fun s y => Continuity.rho (g H) (f H) (s,y)
def A (i j : Fin 2) : Scalar := fun s y => (Graph.metric (g H) (f H) (s,y))⁻¹ i j
def β (i : Fin 2) : Scalar := fun s y => a H s y * Graph.normal (g H) (f H) (s,y) i.castSucc
def K (i j : Fin 2) : Scalar := fun s y => A H i j s y - (1:Mat 2) i j
def dK (i j : Fin 2) : Scalar := time (K H i j)

def p : Scalar := fun s y => GraphExtension.Na (c H) (g H) (f H) (X H s y)
def q : Scalar := time (p H)
def J (j : Fin 2) : Scalar := fun s y => -T H (X H s y) (N H (X H s y)) (Xj H j s y)
def M (i j : Fin 2) : Scalar := fun s y => T H (X H s y) (Xj H i s y) (Xj H j s y)
def h₁ : Scalar := fun s y => (levels H).h₁ (tensor H) (X H s y)
def FD : Scalar := fun s y => (levels H).FD (tensor H) (X H s y)

def F (i : Fin 2) : Scalar := fun s y => a H s y * ∑ j, A H i j s y * J H j s y
def dF (i : Fin 2) : Scalar := time (F H i)

def G : Scalar := fun s y =>
  (∑ i, spatial i (fun z => Real.log (ρ H s z)) y *
    ∑ j, A H i j s y * spatial j (p H s) y) -
  (∑ i, β H i s y * spatial i (p H s) y) +
  (∑ i, (a H s y * spatial i (fun z => Real.log (ρ H s z)) y - spatial i (a H s) y) *
    ∑ j, A H i j s y * J H j s y) + a H s y * (h₁ H s y + FD H s y)

variable {s : ℝ}

theorem before (hs : s ∈ times b) : s < c H := hs.2.trans_lt (chart H).before

theorem mem (hs : s < c H) (y : Plane) : X H s y ∈ U H :=
  ⟨(s,y),⟨hs,trivial⟩,rfl⟩

def leaf (hs : s < c H) (y : Plane) : LocalLevels.level (U H) (phase H) s :=
  ⟨X H s y,mem H hs y,(geometry H).inverse_time (s,y) ⟨hs,trivial⟩⟩

theorem Z_eq (j : Fin 2) (hs : s < c H) (y : Plane) :
    Z H j (X H s y) = Xj H j s y := by
  change Parabolic.Graph.X (slope (f H) (labels _ _ (Φ (f H) (s,y)))) j = _
  rw [(chart H).left (show (s,y) ∈ domain H from ⟨hs,trivial⟩)]
  rfl

theorem X_eq (hs : s ∈ times b) (y : Plane) : X H s y = Φ u.solution.f (s,y) :=
  GraphExtension.Phi_at hs.1 y

theorem p_eq (hs : s ∈ times b) (y : Plane) :
    p H s y = Continuity.Na H.prefix.cap (g H) u.solution.f u.solution.dt (s,y) := by
  rw [p,X_eq H hs]
  exact (geometry H).agreement.Na _ ⟨hs,trivial⟩

end Curvature.Initial.LapseBridge
