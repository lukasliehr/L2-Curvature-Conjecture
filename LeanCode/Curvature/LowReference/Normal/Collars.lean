import Curvature.LowReference.Development.FramedCut
import Curvature.Terminal.WindowBounds.Classes

/-!
# The collars of a framed cover

For `st:fd180-5:normal`. A framed cover of a product `[0,S] × ℝ³` whose coefficients satisfy the
crossing bounds is a collar cover of `st:fm039-2:reference-collars`. On every interval the
coefficient paths restrict with the same constants, the curvature entries are paths by
`st:fm198-1:coordinate-curvature`, the Fermi fields stay orthonormal on the whole interval, and the
Fermi equation of the product over the interval is the one for the connection of the full product.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.NormalCollars

open Bel (ChartPoint)
open Connection.Fermi (RotatedFrame frame_orthonormal)
open Coulomb (Mat₃)
open Harmonic (X)
open Optical
open Optical.Lapse (Framed)
open Optical.NormalizedPhase.Interval
open Strategy.NormalGraph (Collar CollarCover windowDerivative windowDerivative_eq)
open Terminal (FramedCover FramedInterval spatialFrame)
open Terminal.WindowBounds (CoefficientPaths curvature_class)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S a b l ν : ℝ} {B : Framed S}

/-- A solution of the Fermi equation of the product over `[a,b]` solves the equation of the collar
definition, whose derivatives are taken within `[a,b] × ℝ³` and whose connection and acceleration
are those of the full product. -/
theorem fermi_window (hab : a < b) (hs : Icc a b ⊆ Icc 0 S) {V : ChartPoint → X}
    (hV : Slab.Smooth (Icc a b) V)
    (hf : Coulomb.Leaf.Fermi (restrict B hab hs) (Coulomb.Leaf.lift V)) {z : ChartPoint}
    (hz : z ∈ window a b) : windowDerivative B a b (fun y => (0,V y)) z (B.T z) =
      B.metric z (B.derivative B.T z (B.T z)) (0,V z) • B.T z := by
  let P := restrict B hab hs
  let r : Time.Domain.closedInterval hab := ⟨z.1,hz.1⟩
  let q := slice r z.2
  have hT : dι q (Coulomb.Leaf.T P q) = B.T z := P.normal_eq q
  have h₁ := P.connection (Coulomb.Leaf.spatial_slab hV) (Coulomb.Leaf.dι_lift V) q
    (Coulomb.Leaf.T P q)
  have h₂ := congrArg (dι q) (hf q)
  rw [map_smul,hT] at h₂
  rw [hT] at h₁
  have h₃ : P.field q (Coulomb.Leaf.shape P q (Coulomb.Leaf.T P q)) (Coulomb.Leaf.lift V q) =
      B.metric z (B.derivative B.T z (B.T z)) (0,V z) := by
    rw [SlabMetric.field_apply,Coulomb.Leaf.shape_coordinates,Coulomb.Leaf.dι_lift,hT]
    have h₄ := (restrict_cov (B := B) hab hs hz B.T (B.T z)).trans (windowDerivative_eq hab hs hz
      ((B.T_smooth z ⟨hs hz.1,mem_univ _⟩).differentiableWithinAt (by simp)) (B.T z))
    exact congrArg (fun u => B.metric z u (0,V z)) h₄
  rw [h₃] at h₂
  exact ((restrict_cov (B := B) hab hs hz _ _).symm.trans h₁.symm).trans h₂

/-- One framed interval with the crossing bounds is a collar with the same constants, Fermi fields
and logarithm. -/
def collar (C : CoefficientBounds a b l ν B.leafMetric (fun t x => B.n (t,x)) (framedSecond B))
    (h : FramedInterval B a b) : Collar B a b where
  c := ν
  P := l
  c_pos := C.lower.1
  one_le := C.one_le
  lapse := C.lapse
  comparable := C.comparable
  bounded_metric := C.bounded_metric
  bounded_inverse := C.bounded_inverse
  bounded_lapse := C.bounded_lapse
  bounded_reciprocal := C.bounded_reciprocal
  metric_path := C.metric_path
  lapse_path := C.lapse_path
  second_path q := by
    have h₁ := C.second_path q
    simp only [components_second] at h₁
    exact h₁
  curvature_path q := (curvature_class h.lt h.subset
    { bounded_metric := C.bounded_metric
      bounded_inverse := C.bounded_inverse
      bounded_lapse := C.bounded_lapse
      bounded_reciprocal := C.bounded_reciprocal
      metric_path := C.metric_path
      lapse_path := C.lapse_path
      second_path := fun m => by
        have h₁ := C.second_path m
        simp only [components_second] at h₁
        exact h₁ }).path q
  tail := C.tail
  F := h.F
  φ := h.φ
  smooth_F i := (smooth_iff h.lt).mp (Connection.Temporal.slab_chart.mp (h.rotated.smooth_frame i))
  smooth_φ := (smooth_iff h.lt).mp (Connection.Temporal.slab_chart.mp h.rotated.smooth_angle)
  orthonormal z hz i k := frame_orthonormal (Terminal.window B h.lt h.subset) rfl
    h.rotated.smooth_frame h.rotated.fermi h.rotated.initial hz.1 z.2 i k
  skew := h.rotated.skew
  fermi _ hz i := fermi_window h.lt h.subset (h.rotated.smooth_frame i) (h.rotated.fermi i) hz
  rotation z hz i := by
    refine Prod.ext ?_ ?_
    · rw [B.spatial_time ⟨h.subset hz.1,mem_univ _⟩ i,Prod.fst_sum]
      simp
    · rw [Prod.snd_sum]
      exact h.rotated.rotation z hz i
  frame_path := h.rotated.frame_path
  angle_path := h.rotated.angle_path
  angle_elliptic i k := h.rotated.angle_elliptic.linear h.lt.le (JetData.matrixEntry i k)

/-- A framed cover of a product with the crossing bounds is a collar cover with the same
intervals. -/
def collarCover (C : CoefficientBounds 0 S l ν B.leafMetric (fun t x => B.n (t,x)) (framedSecond B))
    (h : FramedCover B) : CollarCover B where
  N := h.N
  a := h.left
  b := h.right
  nonempty := by
    obtain ⟨j,-⟩ := h.cover 0 ⟨le_rfl,B.length.le⟩
    exact j.pos
  lt j := (h.interval j).lt
  cover := by
    refine Subset.antisymm (iUnion_subset fun j => (h.interval j).subset) fun t ht => ?_
    obtain ⟨j,hj⟩ := h.cover t ht
    exact mem_iUnion.mpr ⟨j,mem_of_mem_nhdsWithin ht hj⟩
  collar j := collar (C.restrict B.length (h.interval j).lt (h.interval j).subset) (h.interval j)

end Curvature.LowReference.NormalCollars
