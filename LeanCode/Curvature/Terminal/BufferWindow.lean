import Curvature.Coulomb.Data.Rotation
import Curvature.Coulomb.Data.Window
import Curvature.Coulomb.Window.PathProducts
import Curvature.Terminal.BufferWindow.Sizes
import Curvature.Terminal.BufferWindow.Slices
import Curvature.Terminal.CoefficientWindow

/-!
# Classical and Coulomb data from coefficient bounds

Lemma `st:fd198-2:buffer-data`. Take a coefficient record on `[s,u]` with its six constants. The
product `-n²dt² + g(t)` of the lapse and the metrics of the record is a vacuum normal product with
maximal leaves. Its leaves are isometric to the leaves of the development by `Y_t = X_t ∘ x⁻¹`, so
the slice hypotheses hold with the same constants and the sum of the eleven norms is the geometric
window size. This gives classical buffer data for `(ν,Λ,C_S,H)`. With a smooth orthonormal spatial
frame whose rotational one-form is a smooth path into every `H^q(dx)` the metrics and the lapse form
a normal Coulomb window with the constants `C_S,K,C_A`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open BufferWindow (bounds_eq exhausted_pull leafMap leaf_isometry ricci_pull second_eq slice_borel
  sobolev_pull trace_zero)
open Coulomb (BufferData FrameFamily WindowData)
open Coulomb.Window (BoundedPath SobolevPath)
open Harmonic (X)
open Optical.NormalData (Event)
open Sobolev (classicalGradient)
open Temporal (Leaf)
open WindowBounds (CoordinateWindow)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)

/-- The coordinate array of a slice metric has the Cartesian components as entries. -/
theorem BufferWindow.array_components {J : Time.Domain} (P : SlabMetric J) (t : ℝ) :
    Coulomb.Leaf.array P t = components fun y : X => P.h (t,y) := by
  funext y
  ext i j
  exact CoordinateDensity.matrix_apply _ y i j

universe v

variable {D : MaximalData.{v}} {Λ₀ : ℝ} {C : InitialCoordinates D Λ₀} {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {s u : ℝ} {c : WindowConstants}

namespace CoefficientWindow

variable (R : CoefficientWindow C d s u c)

/-- The normal product `-n²dt² + g(t)` on `[s,u] × ℝ³` of the lapse and metrics of the record. -/
def slab : SlabMetric (Time.Domain.closedInterval R.lt) := R.window.slab

/-- The fields of the product are those of the record. -/
theorem slab_fields (z : Event) : R.slab.n z = LowReference.chartLapse I h t F C.x z.1 z.2 ∧
    R.slab.h z = LowReference.chartMetric d C.x z.1 z.2 := ⟨rfl,rfl⟩

theorem slab_array (r : ℝ) : Coulomb.Leaf.array R.slab r =
    components (LowReference.chartMetric d C.x r) := BufferWindow.array_components R.slab r

theorem slab_second {r : ℝ} (hr : r ∈ Icc s u) : Coulomb.Leaf.secondArray R.slab r =
    components (LowReference.chartSecond d C.x r) := by
  funext y
  ext i j
  refine (Coulomb.Leaf.secondArray_apply R.slab ⟨r,hr⟩ y i j).trans ?_
  exact congrArg (fun G : BilinearField S₃ X => components G y i j)
    (second_eq R.window ⟨r,hr⟩ R.smooth)

/-- **Lemma** `st:fd198-2:buffer-data`, the classical buffer data on `[s,u]` for `(ν,Λ,C_S,H)`. -/
def buffer : BufferData s u c.ν c.Λ c.C_S c.H where
  J := Time.Domain.closedInterval R.lt
  space := R.slab
  le := R.lt.le
  subset := Subset.rfl
  full _ := rfl
  vacuum q _ := BufferWindow.vacuum R.window R.smooth q
  maximal r hr y := trace_zero R.window ⟨r,hr⟩ R.smooth y
  c_pos := c.lower.1
  lapse := R.lapse
  one_le := c.one_le
  comparable := R.comparable
  one_le_S := c.one_le_S
  sobolev r hr := sobolev_pull (leafMap R.window ⟨r,hr⟩) _ (d.datum ⟨r,R.subset hr⟩).metric
    (leaf_isometry R.window ⟨r,hr⟩) (slice_borel.1.mp (R.sobolev ⟨r,R.subset hr⟩ hr))
  bounded_metric m := (R.bounded_metric m).congr fun r _ => R.slab_array r
  bounded_inverse m := (R.bounded_inverse m).congr fun r _ => by rw [R.slab_array r]
  bounded_lapse := R.bounded_lapse
  bounded_reciprocal := R.bounded_reciprocal
  metric_path m := (R.metric_path m).congr fun r _ => by rw [R.slab_array r]
  lapse_path := R.lapse_path
  second_path m := (R.second_path m).congr fun r hr => R.slab_second hr
  H_nonneg := c.nonneg
  bound r hr := (bounds_eq R.window ⟨r,hr⟩ R.smooth).trans_le (R.size ⟨r,R.subset hr⟩ hr)

/-- A jointly smooth spatial frame on `[s,u]`, orthonormal for the metrics of the record, with the
rotational one-form in `C^∞([s,u];H^q(dx))` for every q. -/
structure IsSpatialFrame (G : Fin 3 → Event → X) : Prop where
  smooth : ∀ j, ContDiffOn ℝ ∞ (G j) (Icc s u ×ˢ univ)
  orthonormal : ∀ r ∈ Icc s u, ∀ (y : X) (i j : Fin 3),
    LowReference.chartMetric d C.x r y (G i (r,y)) (G j (r,y)) = if i = j then 1 else 0
  path : ∀ q, SobolevPath s u ⊤ q fun r =>
    Coulomb.components (Coulomb.Leaf.rotation R.slab G r)

/-- **Lemma** `st:fd198-2:buffer-data`, the normal Coulomb window of the metrics, the lapse and a
spatial frame with the constants `C_S,K,C_A`. -/
def frameWindow {G : Fin 3 → Event → X} (hG : R.IsSpatialFrame G) :
    WindowData s u c.C_S c.K c.C_A where
  n := R.slab.n
  h := R.slab.h
  E := G
  le := R.lt.le
  smooth_h := (Coulomb.familySmooth_iff R.lt).mpr R.slab.smooth_h
  smooth_E j := (Coulomb.familySmooth_iff R.lt).mpr
    ((Coulomb.slab_smooth_iff R.lt).mpr (hG.smooth j))
  symm r hr y := R.slab.h_symm (p := (r,y)) ⟨hr,mem_univ _⟩
  pos r hr y := R.slab.h_pos (p := (r,y)) ⟨hr,mem_univ _⟩
  ortho := hG.orthonormal
  smooth_n _ := R.slab.smooth_n
  lapse _ r hr y := ⟨c.lower.1.trans_le (R.lapse r hr y).1,(R.lapse r hr y).2⟩
  one_le_S := c.one_le_S
  one_le_K := c.one_le_K
  one_le_A := c.one_le_A
  comparable := ⟨c.Λ,c.one_le,R.comparable⟩
  sobolev := R.buffer.sobolev
  ricci r hr := ricci_pull (leafMap R.window ⟨r,hr⟩) _ (d.datum ⟨r,R.subset hr⟩).metric
    (leaf_isometry R.window ⟨r,hr⟩) (slice_borel.2.1.mp (R.ricci ⟨r,R.subset hr⟩ hr))
  exhausted r hr := exhausted_pull (leafMap R.window ⟨r,hr⟩) _ (d.datum ⟨r,R.subset hr⟩).metric
    (leaf_isometry R.window ⟨r,hr⟩) (slice_borel.2.2.mp (R.exhausted ⟨r,R.subset hr⟩ hr))
  bounded_metric := R.buffer.bounded_metric
  bounded_inverse := R.buffer.bounded_inverse
  bounded_lapse _ := R.bounded_lapse
  bounded_reciprocal _ := R.bounded_reciprocal
  gradient_path := R.buffer.metric_path
  connection_path m := (hG.path m).congr fun r hr => congrArg Coulomb.components
    ((FrameFamily.connection_eq _ hr).trans (Coulomb.Leaf.rotation_eq R.slab ⟨r,hr⟩ G).symm)

/-- **Lemma** `st:fd198-2:buffer-data`. A coefficient record on `[s,u]` gives classical buffer data
for `(ν,Λ,C_S,H)` on the product of its metrics and its lapse. With a jointly smooth spatial
orthonormal frame F whose coordinate rotational one-form is in `C^∞([s,u];H^q(dx))` for every q the
triple `(g,n,F)` is a normal Coulomb window with the constants `C_S,K,C_A`. -/
theorem buffer_data :
    (∃ B : BufferData s u c.ν c.Λ c.C_S c.H, B.J = Time.Domain.closedInterval R.lt ∧
      ∀ z, B.space.n z = LowReference.chartLapse I h t F C.x z.1 z.2 ∧
        B.space.h z = LowReference.chartMetric d C.x z.1 z.2) ∧
    ∀ G : Fin 3 → Event → X, R.IsSpatialFrame G →
      ∃ W : WindowData s u c.C_S c.K c.C_A, W.E = G ∧
        ∀ z, W.n z = LowReference.chartLapse I h t F C.x z.1 z.2 ∧
          W.h z = LowReference.chartMetric d C.x z.1 z.2 :=
  ⟨⟨R.buffer,rfl,fun _ => ⟨rfl,rfl⟩⟩,fun _ hG => ⟨R.frameWindow hG,rfl,fun _ => ⟨rfl,rfl⟩⟩⟩

end CoefficientWindow
end Curvature.Terminal
