import Curvature.Initial.FirstOrder.Basic
import Curvature.Initial.Continuity.Frame
import Curvature.Initial.Continuity.Rotation.Connection
import Curvature.Initial.GraphMeasures.Bounds
import Curvature.Tensor.Derivative.Slots

/-!
# Real and complexified mixed tensors in Cartesian coordinates

Lemma 53.14 (`st:fd067-1:graph-first-order`). The index m counts real
copies, one for real tensors and two for complexified tensors. The
array representation uses the project's mixed tensor action, with r
upper slots and s lower slots. The two norms use the orthonormal frame
of Definition 45.1 and its dual, including the derivative direction.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Label Plane Ambient)
open RicciCoordinates (Mat form field)
open Continuity (region box invRoot frame)
open Curvature.Tensor (Entries act covar)
open Sobolev (axis)

abbrev Word (n : ℕ) := Fin n → Fin 3
abbrev Slot (m r s : ℕ) := Fin m × Word r × Word s
abbrev Array (m r s : ℕ) := Fin m → Entries (Fin 3) r s
abbrev TField (m r s : ℕ) := Fin m → Ambient → Entries (Fin 3) r s

variable {m r s : ℕ} {b : ℝ} {g : Field} {f dt : Label → ℝ} {T : TField m r s}

def component (A : Array m r s) (i : Slot m r s) : ℝ := A i.1 i.2.1 i.2.2

def values (T : TField m r s) (x : Ambient) : Array m r s := fun l => T l x

def entry (T : TField m r s) (i : Slot m r s) (x : Ambient) := component (values T x) i

def Smooth (b : ℝ) (f : Label → ℝ) (T : TField m r s) : Prop :=
  ∀ i, ∀ x ∈ region b f, ∃ F : Ambient → ℝ,
    ContDiffAt ℝ ∞ F x ∧ entry T i =ᶠ[𝓝[region b f] x] F

theorem Smooth.regular (hT : Smooth b f T) : ∀ i, ContDiffOn ℝ 1 (entry T i) (region b f) := by
  intro i x hx
  obtain ⟨F,hF,he⟩ := hT i x hx
  exact ((hF.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffWithinAt).congr_of_eventuallyEq_of_mem he hx

def change (B A : Mat 3) (W : Array m r s) : Array m r s := fun l => Curvature.Tensor.act B A (W l)

def ortho (G : Mat 3) (W : Array m r s) := change (invRoot G)⁻¹ (invRoot G) W

def length (G : Mat 3) (W : Array m r s) :=
  Real.sqrt (∑ i, component (ortho G W) i ^ 2)

def size (g : Field) (T : TField m r s) (x : Ambient) := length (g x) (values T x)

def gamma (g : Field) (x v : Ambient) : Mat 3 :=
  Matrix.of fun i j => Chart.christoffel (field g) x v (axis j) i

def ordinary (b : ℝ) (f : Label → ℝ) (T : TField m r s) (x v : Ambient) : Array m r s :=
  fun l => Matrix.of fun I J => fderivWithin ℝ (entry T (l,I,J)) (region b f) x v

def cov (b : ℝ) (g : Field) (f : Label → ℝ) (T : TField m r s)
    (x v : Ambient) : Array m r s :=
  fun l => covar (gamma g x v) (T l x) (ordinary b f T x v l)

def derivSize (b : ℝ) (g : Field) (f : Label → ℝ) (T : TField m r s) (x : Ambient) :=
  Real.sqrt (∑ a, length (g x) (cov b g f T x (frame (g x) a)) ^ 2)

theorem length_sq (G : Mat 3) (W : Array m r s) :
    length G W ^ 2 = ∑ i, component (ortho G W) i ^ 2 := Real.sq_sqrt (by positivity)

theorem length_nonneg (G : Mat 3) (W : Array m r s) : 0 ≤ length G W :=
  Real.sqrt_nonneg _

theorem derivSize_sq (b : ℝ) (g : Field) (f : Label → ℝ) (T : TField m r s) (x : Ambient) :
    derivSize b g f T x ^ 2 = ∑ a, length (g x) (cov b g f T x (frame (g x) a)) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem unique (h : GraphMeasures.Data b g f dt) : UniqueDiffOn ℝ (region b f) := by
  refine (Continuity.box_unique h.span).image (f := Parabolic.Graph.Φ f)
    (f' := fderivWithin ℝ (Parabolic.Graph.Φ f) (box b))
    (fun x hx => (h.smooth_graph.differentiableOn (by simp) _ hx).hasFDerivWithinAt) ?_
  intro w hw
  refine Function.Surjective.denseRange fun z => ?_
  let y := Parabolic.Graph.horizontal z
  let t := (Parabolic.Graph.vertical z - inner ℝ (Parabolic.Graph.slope f w) y) / dt w
  refine ⟨(t,y),?_⟩
  have he := h.derivative_formula w hw (WithLp.toLp 2 (t,y))
  change fderivWithin ℝ (Parabolic.Graph.Φ f) (box b) w (t,y) =
    Parabolic.Graph.point y (dt w * t + inner ℝ (Parabolic.Graph.slope f w) y) at he
  rw [he,show dt w * t = Parabolic.Graph.vertical z - inner ℝ (Parabolic.Graph.slope f w) y
    from mul_div_cancel₀ _ (h.positive w hw).ne',sub_add_cancel]
  exact Parabolic.Graph.point_split _

end Curvature.Initial.FirstOrder.Tensor
