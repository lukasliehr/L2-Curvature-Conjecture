import Curvature.Coulomb.Restart.Overlap.OldFrame
import Curvature.Terminal.FermiWindow.CoulombTrace

/-!
# The Coulomb condition of a frame over a normal product

For `st:fd198-2:short-overlap`. A smooth orthonormal frame `E` of the slices of a maximal normal
product gives the connection setting of `(T,E₁,E₂,E₃)`. Its spatial divergence in the rotational
entries is the sum in (S4), written for the fields `E`. Hence (S4) is the rotational Coulomb
condition of Definition `st:connection:connection` (5). Both sides are the trace of the covariant
derivative of the external one-form `Γ(X) = (A_X)_rot` of the leaf.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ShortOverlap

open Connection.Temporal (SlabFrame shapeTrace)
open Coulomb (cov rotational traceForm)
open Coulomb.Overlap (external_trace slab_external)
open Harmonic (X)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open ProductSlab (slice_level)

local notation "I" => 𝓘(ℝ, X)
local notation "A" => Optical.NormalizedPhase.Interval.model

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {J : Time.Domain} {P : SlabMetric J} {E : Fin 3 → Event → X} (h : SlabFrame P E)
    (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) (r : J)

/-- The spatial divergence of the setting as a trace on the leaf. -/
theorem setting_trace {g : BilinearField I X} (he : inducedField I A (slice r) P.field = g)
    (hg : IsRiemannian I g) (x : X) (j l : Fin 3) :
    traceForm hg (cov hg.toSmoothMetric (rotational hg.toSmoothMetric fun i x => E i (r.val,x)))
      x j l = (h.setting hm).S (slice r x) j.succ l.succ := by
  have h₁ := slab_external h hm r he hg
  subst he
  rw [← h₁]
  exact external_trace (h.setting hm) (slice_level r) x j l

/-- The rotational entries of the spatial divergence are the sums in (S4). -/
theorem setting_sum (x : X) (j l : Fin 3) :
    (h.setting hm).S (slice r x) j.succ l.succ = coulombSum P E j l (r.val,x) := by
  rw [FermiWindow.coulombSum_trace P h.smooth r x (h.leaf r) j l, Coulomb.Leaf.rotation_eq]
  exact (setting_trace h hm r (Coulomb.Leaf.induced P r) (Coulomb.Leaf.riemannian P r) x j l).symm

/-- The Coulomb condition (S4) of the fields is the rotational Coulomb condition of the setting. -/
theorem setting_coulomb : (h.setting hm).Coulomb ↔
    ∀ z ∈ P.slab, ∀ j l, coulombSum P E j l z = 0 := by
  constructor
  · intro hc z hz j l
    exact (setting_sum h hm ⟨z.1, hz.1⟩ z.2 j l).symm.trans
      (congrFun (congrFun (hc (slice ⟨z.1, hz.1⟩ z.2)) j) l)
  · intro hc q
    ext j l
    exact (setting_sum h hm q.1 q.2 j l).trans (hc _ (incl_mem q) j l)

end Curvature.Terminal.ShortOverlap
