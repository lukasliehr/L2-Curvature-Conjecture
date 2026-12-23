import Curvature.Coulomb.Data.CurvatureSource
import Curvature.Coulomb.Data.FermiFrame
import Curvature.Coulomb.Window.Transport
import Curvature.ProductSlab.Slices

/-!
# The connection setting of a frame on buffer data

The last statement of `st:fd042-1:fermi-frame`. For `s < b` a smooth orthonormal frame E of the
leaves gives the smooth basis `(T,E)` on the closed product `[s,b] × ℝ³`. The leaves are the levels
of the time function, also at the caps, and they are maximal. For a Fermi frame this setting
satisfies the hypotheses of the frame transport equations.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)

local notation "I" => 𝓘(ℝ, X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

namespace BufferData

variable {s b c l C_S H t : ℝ} (B : BufferData s b c l C_S H) {E : Fin 3 → Event → X}

/-- For `s < b` every point of the interval of the product is in `[s,b]`. -/
theorem time_mem (hs : s < b) (r : B.J) : r.val ∈ Icc s b := B.full hs ▸ r.property

/-- A smooth orthonormal frame on all leaves of buffer data with `s < b`. -/
structure IsFrame (E : Fin 3 → Event → X) : Prop where
  lt : s < b
  smooth : ∀ i, FamilySmooth s b (E i)
  frame : ∀ t (ht : t ∈ Icc s b), Frame (Leaf.metric B.space (B.time ht)) fun i x => E i (t,x)

variable {B}

theorem IsFrame.leaf (h : IsFrame B E) (r : B.J) :
    Frame (Leaf.metric B.space r) fun i x => E i (r.val,x) := h.frame r.val (B.time_mem h.lt r)

theorem IsFrame.slab (h : IsFrame B E) (i : Fin 3) : Slab.Smooth B.J.carrier (E i) :=
  full_smooth h.lt (h.smooth i)

/-- The basis `(T,E₁,E₂,E₃)` at every point of the closed product. -/
def IsFrame.basis (h : IsFrame B E) (q : B.J × X) : Basis (Fin 4) ℝ (TangentSpace A q) :=
  Leaf.adapted B.space q.1 (h.leaf q.1) q.2

theorem IsFrame.basis_zero (h : IsFrame B E) (q : B.J × X) : h.basis q 0 = Leaf.T B.space q :=
  Leaf.adapted_apply B.space q.1 (h.leaf q.1) q.2 0

theorem IsFrame.basis_succ (h : IsFrame B E) (q : B.J × X) (i : Fin 3) :
    h.basis q i.succ = Leaf.lift (E i) q :=
  (Leaf.adapted_apply B.space q.1 (h.leaf q.1) q.2 i.succ).trans
    (Leaf.lift_slice (E i) q.1 q.2).symm

/-- The metric and the frame `(T,E)` give the connection setting through both caps. -/
def IsFrame.setting (h : IsFrame B E) :
    Connection.Setting A B.space.field (cutClock B.J) where
  dim := B.space.temporal.dimension
  atlas := transitions
  metric := B.space.lorentzian
  orientation := B.space.temporal.orientation
  clock := cut_clock
  timelike := B.space.timelike
  past := B.space.temporal.negative_gradient_future
  levels := ProductSlab.product_levels B.J
  frame := h.basis
  orthonormal q := Leaf.adapted_lorentz B.space q.1 (h.leaf q.1) q.2
  first := h.basis_zero
  smooth i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [show (fun q => h.basis q 0) = Leaf.T B.space from funext h.basis_zero]
      exact Leaf.T_smooth B.space
    · rw [show (fun q => h.basis q i.succ) = Leaf.lift (E i) from
        funext fun q => h.basis_succ q i]
      exact Leaf.lift_smooth (h.slab i)
  maximal q := by
    have hq := B.time_mem h.lt q.1
    have hf := h.leaf q.1
    have hm := B.maximal q.1.val hq q.2
    rw [traceForm,Sequence.Bundle.trace_apply (Leaf.riemannian B.space q.1) (hf.ortho q.2)] at hm
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hm
    rw [h.basis_succ,hf.basis_apply]
    have hl := Leaf.lift_slice (E i) q.1 q.2
    change B.space.lorentzian.toSmoothMetric.secondForm (cutClock B.J) (slice q.1 q.2)
      (Leaf.lift (E i) (slice q.1 q.2)) (Leaf.lift (E i) (slice q.1 q.2)) = _
    rw [hl]
    rfl

variable (h : IsFrame B E)

theorem IsFrame.setting_metric : h.setting.metric = B.space.lorentzian := rfl

theorem IsFrame.setting_zero (q : B.J × X) : h.setting.e 0 q = Leaf.T B.space q := h.basis_zero q

theorem IsFrame.setting_succ (q : B.J × X) (i : Fin 3) :
    h.setting.e i.succ q = Leaf.lift (E i) q := h.basis_succ q i

/-- A Fermi frame satisfies the hypotheses of the frame transport equations. -/
theorem IsFrame.fermi (hE : ∀ i, Leaf.Fermi B.space (Leaf.lift (E i))) :
    Transport.FermiFrame h.setting univ fun i => Leaf.lift (E i) where
  isOpen := isOpen_univ
  smooth i p _ := Leaf.lift_smooth (h.slab i) p
  adapted q _ i := by
    have hl := Leaf.push_normal B.space q.1 q.2 (E i (q.1.val,q.2))
    rw [← Leaf.lift_slice] at hl
    exact hl
  orthonormal q _ i j := by
    have hl := (Leaf.push_pair B.space q.1 q.2 _ _).trans ((h.leaf q.1).orthonormal q.2 i j)
    rw [← Leaf.lift_slice,← Leaf.lift_slice] at hl
    exact hl
  fermi := fun q _ i => hE i q

/-- The Fermi frame of buffer data with `s < b` is a frame of this kind. -/
theorem IsFermi.isFrame {E₀ : Fin 3 → X → X} (hE : IsFermi B E₀ E)
    (h₀ : Frame (Leaf.metric B.space (B.time (left_mem_Icc.mpr B.le))) E₀) (hs : s < b) :
    IsFrame B E := ⟨hs,hE.smooth,fun _ ht => hE.frame h₀ ht⟩

end BufferData
end Curvature.Coulomb
