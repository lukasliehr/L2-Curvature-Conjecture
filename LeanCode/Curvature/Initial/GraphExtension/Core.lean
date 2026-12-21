import Curvature.Initial.Continuity.Bootstrap
import Curvature.Initial.WeightedJets

/-!
# Cartesian decay on a graph strip

Definition `st:fd067-1:rapid-field` uses the full Euclidean norm
of the components after each ambient coordinate derivative. The
constant is common to the finite collection of orders through j.
For `st:fd067-1:graph-extension` the fields below are ambient
fields on the entire open image of the extended chart.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed labels)
open Continuity (box)
open Sobolev (axis indices)
open RicciCoordinates (form grad)

abbrev Tensor (r t : ℕ) :=
  EuclideanSpace ℝ ((Fin r → Fin 3) × (Fin t → Fin 3))

def Rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (Y : Label → Ambient) (j : ℕ) (T : Ambient → E) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ box b, ∀ β ∈ indices 3 j,
    ‖Mixed.derivs axis β T (Y w)‖ ≤ C * Continuation.Weight.power (-(m:ℝ)) w.2

structure Chart (g k : Field) (b c : ℝ) (f : Label → ℝ) : Prop where
  prepared : Local.Prepared 1 g k
  before : b < c
  lower : -1 ≤ b
  rising : Graph.Rising (Iio c) f
  speed_lower : ∃ δ > 0, ∀ w ∈ box b, δ ≤ speed f w
  slope_le : ∀ w ∈ box b, ‖Graph.slope f w‖ ≤ 1
  rapid : ∀ (n m : ℕ) (v : Fin n → Label), ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ box b,
    ‖iteratedFDeriv ℝ n (fun z => f z - z.1) w v‖ ≤ C * Continuation.Weight.power (-(m:ℝ)) w.2

variable (c : ℝ) (g : Field) (f : Label → ℝ)

def U := Graph.image (Iio c) f

def lapse := Continuity.a g f (speed f) ∘ labels (Iio c) f

def normal := Graph.normal g f ∘ labels (Iio c) f

def gauss := Continuity.gauss g f ∘ labels (Iio c) f

def Na (x : Ambient) := fderiv ℝ (lapse c g f) x (normal c g f x)

def projection (x v : Ambient) :=
  v - form (g x) (normal c g f x) v • normal c g f x

def covD (x v : Ambient) :=
  fderiv ℝ (normal c g f) x v + Graph.connection (g x) (grad g x) v (normal c g f x)

def second (x v w : Ambient) :=
  form (g x) (covD c g f x (projection c g f x v)) (projection c g f x w)

def theta (x : Ambient) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun ij => second c g f x (axis ij.1) (axis ij.2)

structure Fields (b c : ℝ) (g : Field) (f : Label → ℝ) : Prop where
  lapse : ∀ j, Rapid b (Φ f) j (fun x => GraphExtension.lapse c g f x - 1)
  normal : ∀ j, Rapid b (Φ f) j (fun x => GraphExtension.normal c g f x - axis (Fin.last 2))
  theta : ∀ j, Rapid b (Φ f) j (GraphExtension.theta c g f)
  gauss : ∀ j, Rapid b (Φ f) j (GraphExtension.gauss c g f)
  Na : ∀ j, Rapid b (Φ f) j (GraphExtension.Na c g f)

namespace Chart
variable {b c : ℝ} {g k : Field} {f : Label → ℝ} (h : Chart g k b c f)

include h

theorem subset : box b ⊆ Graph.strip (Iio c) :=
  fun _ hw => ⟨hw.1.2.trans_lt h.before,trivial⟩

theorem left {w : Label} (hw : w ∈ Graph.strip (Iio c)) : labels (Iio c) f (Φ f w) = w :=
  h.rising.time.labels_left h.rising.positive hw

theorem maps : MapsTo (Φ f) (Graph.strip (Iio c)) (U c f) :=
  (h.rising.time.injective h.rising.positive).bijOn_image.mapsTo

theorem open_U : IsOpen (U c f) := h.rising.open_image

theorem lapse_value {w : Label} (hw : w ∈ Graph.strip (Iio c)) :
    lapse c g f (Φ f w) = Continuity.a g f (speed f) w :=
  by rw [lapse,Function.comp_apply,h.left hw]

theorem normal_value {w : Label} (hw : w ∈ Graph.strip (Iio c)) :
    normal c g f (Φ f w) = Graph.normal g f w :=
  by rw [normal,Function.comp_apply,h.left hw]

theorem gauss_value {w : Label} (hw : w ∈ Graph.strip (Iio c)) :
    gauss c g f (Φ f w) = Continuity.gauss g f w :=
  by rw [gauss,Function.comp_apply,h.left hw]

end Chart

end Curvature.Initial.GraphExtension
