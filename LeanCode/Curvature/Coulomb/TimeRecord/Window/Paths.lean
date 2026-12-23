import Curvature.Coulomb.TimeRecord.Input
import Curvature.Coulomb.TimeRecord.Spatial
import Curvature.Coulomb.TimeRecord.Window.Input

/-!
# Paths of the frame and of the connection on a framed window

For `st:a20-reference-buffer:qualitative`. On every interval of the framed cover the frame is the
rotation `F exp φ` of an orthonormal Fermi frame. The Fermi lemma gives the paths of E and `D_xE`
there, and the lemma on the temporal input gives those of `A₀` and `∂_tA₀`. All values and classical
derivatives come from the same fields on `[0,a]`, and every time has a relative neighbourhood in one
of the intervals. So the paths hold on `[0,a]`, and with the paths of the spatial connection all
hypotheses of the spatial and of the temporal record are verified.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint)
open Connection.Fermi (fermi_paths)
open Coulomb.Window (BoundedPath LpPath SobolevPath)
open Harmonic (X)
open LowReference (ClassB arrayField boundedPath_orders smooth_frame sobolevPath_orders
  spaceGradient timeDerivative)
open Optical.Lapse (Framed slab)
open Sobolev (classicalGradient)
open Strategy (Pair)
open Terminal (FramedCover SixClass TemporalInput classB_of_paths spatialFrame temporal_framed
  temporal_narrow)

/-- The paths of `st:a20-reference-buffer:qualitative` on `[0,a]`, at every pair of orders `m,r`,
with the array norms and `dx`. The frame is `e_i = E_i^p ∂_p`. The connection is given by its
independent lowered entries and by the full lowered matrices `(A_i)_{αβ}`, `(A₀)_{αβ}`. -/
structure WindowPaths {a : ℝ} (B : Framed a) : Prop where
  frame : ∀ m r : ℕ, BoundedPath 0 a r m (LowReference.frameArray B)
  frame_gradient : ∀ m r : ℕ,
    SobolevPath 0 a r m fun t => classicalGradient (LowReference.frameArray B t)
  connection : ∀ m r : ℕ, SobolevPath 0 a r m fun t x => arrayField B.pairs (t,x)
  connection_full : ∀ m r : ℕ, SobolevPath 0 a r m fun t x =>
    arrayField (fun k : Fin 3 × Fin 4 × Fin 4 => B.conn k.1.succ k.2.1 k.2.2) (t,x)
  temporal : LpPath (Icc 0 a) 6 volume fun t (x : X) => arrayField B.pairs₀ (t,x)
  temporal_full : LpPath (Icc 0 a) 6 volume fun t (x : X) =>
    arrayField (fun k : Fin 4 × Fin 4 => B.conn 0 k.1 k.2) (t,x)
  temporal_gradient : ∀ m : ℕ,
    SobolevPath 0 a 0 m fun t x => spaceGradient (arrayField B.pairs₀) (t,x)
  temporal_gradient_full : ∀ m : ℕ, SobolevPath 0 a 0 m fun t x =>
    spaceGradient (arrayField fun k : Fin 4 × Fin 4 => B.conn 0 k.1 k.2) (t,x)

namespace WindowInput

variable {a Λ ν : ℝ} {B : Framed a} (h : WindowInput B Λ ν) (c : FramedCover B)
include h c

/-- The array of the frame is a smooth path in every `C_b^m` and its gradient in every `H^m`. -/
theorem frame_class : ClassB 0 a fun z => LowReference.frameArray B z.1 z.2 :=
  ClassB.glue (cover_times c) (smooth_frame B) fun j => by
    have hF := (fermi_paths (h.productPaths (c.interval j).lt (c.interval j).subset)
      (c.interval j).rotated).1
    exact classB_of_paths (c.interval j).lt (fun m => (hF m).2.2.1) fun m => (hF m).2.2.2

/-- The hypotheses of the spatial record. -/
theorem spatial_input : SpatialInput B Λ ν where
  one_le := h.one_le
  pos := h.pos
  comparison := h.comparison
  lapse := h.lapse
  metric := h.metric
  inverse := h.inverse
  lapse_path := h.lapse_path
  reciprocal := h.reciprocal
  metric_gradient := h.metric_gradient
  lapse_gradient := h.lapse_gradient
  second := h.second
  frame := (h.frame_class c).bounded.path
  frame_gradient := (h.frame_class c).gradient.path

/-- On every interval of the cover the lowered entries of `A₀` are smooth paths in `L⁶` with
gradients in every `H^m`. -/
theorem temporal_entry (j : Fin c.N) (α β : Fin 4) :
    SixClass (c.left j) (c.right j) (B.conn 0 α β) := by
  have hl := (c.interval j).lt
  have hs := (c.interval j).subset
  have ht := TemporalInput.of_rotated (h.productPaths hl hs) (c.interval j).rotated
  have hE (i : Fin 3) : Optical.Slab.Smooth B.times.carrier (spatialFrame B i) :=
    Connection.Temporal.slab_chart.mpr
      ((LowReference.smooth_iff B.length).mpr (B.e_snd_smooth i))
  exact (ht.entry α β).congr fun z hz =>
    (temporal_framed B α β ⟨hs hz.1,mem_univ _⟩).symm.trans
      (temporal_narrow (P := B.slabMetric) hl hs hE α β hz).symm

/-- Every array of lowered entries of `A₀` belongs to `ClassB`. The array and its classical time
derivative are continuous paths in `L⁶(dx)`. -/
theorem temporal_class {ι : Type*} [Fintype ι] (k : ι → Fin 4 × Fin 4) :
    ClassB 0 a (arrayField fun i => B.conn 0 (k i).1 (k i).2) ∧
      LpPath (Icc 0 a) 6 volume (fun t (x : X) =>
        arrayField (fun i => B.conn 0 (k i).1 (k i).2) (t,x)) ∧
      LpPath (Icc 0 a) 6 volume fun t (x : X) =>
        timeDerivative 0 a (arrayField fun i => B.conn 0 (k i).1 (k i).2) (t,x) :=
  six_glue c (array_smooth B.length fun _ => B.conn_smooth _ _ _) fun j =>
    .array fun i => h.temporal_entry c j (k i).1 (k i).2

/-- The hypotheses of the temporal record. -/
theorem time_input : TimeInput B Λ ν := by
  have hs := h.spatial_input c
  have h₀ := h.temporal_class c (fun i : Pair => i.val)
  exact {
    one_le := h.one_le
    pos := h.pos
    comparison := h.comparison
    lapse := h.lapse
    tail := h.tail
    metric := h.metric
    metric_gradient := h.metric_gradient
    frame := hs.frame
    frame_gradient := hs.frame_gradient
    connection := hs.array_classes.2.1.path
    inverse := (boundedPath_orders B.length).mp (h.inverse 0) 1
    lapse_path := (boundedPath_orders B.length).mp (h.lapse_path 0) 1
    reciprocal := (boundedPath_orders B.length).mp (h.reciprocal 0) 1
    slope := (sobolevPath_orders B.length).mp (hs.array_classes.2.2.2.2.2.2.path 2) 1
    temporal := h₀.2.1
    temporal_time := h₀.2.2
    temporal_gradient := (sobolevPath_orders B.length).mp (h₀.1.gradient.path 2) 0
    temporal_gradient_time :=
      (sobolevPath_orders B.length).mp ((h₀.1.time B.length).gradient.path 2) 0 }

/-- All displayed paths of `st:a20-reference-buffer:qualitative`. -/
theorem window_paths : WindowPaths B := by
  have hs := h.spatial_input c
  have h₀ := h.temporal_class c (fun i : Pair => i.val)
  have h₁ := h.temporal_class c (fun k : Fin 4 × Fin 4 => k)
  exact {
    frame := fun m => (boundedPath_orders B.length).mp (hs.frame m)
    frame_gradient := fun m => (sobolevPath_orders B.length).mp (hs.frame_gradient m)
    connection := fun m => (sobolevPath_orders B.length).mp (hs.array_classes.2.1.path m)
    connection_full := fun m => (sobolevPath_orders B.length).mp (hs.array_classes.1.path m)
    temporal := h₀.2.1
    temporal_full := h₁.2.1
    temporal_gradient := fun m => (sobolevPath_orders B.length).mp (h₀.1.gradient.path m) 0
    temporal_gradient_full := fun m =>
      (sobolevPath_orders B.length).mp (h₁.1.gradient.path m) 0 }

end WindowInput

end Curvature.Coulomb.TimeRecord
