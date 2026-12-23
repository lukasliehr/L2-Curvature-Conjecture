import Curvature.Optical.Planar.LeafSlices.Lists
import Curvature.Optical.Planar.LeafSlices.Single
import Curvature.Optical.Planar.LeafSlices.Slab
import Curvature.Optical.Planar.Weak

/-!
# Slab covariant derivatives on leaves

`st:fm095-1:leaf-slices`. Only (P1) is assumed. If `F` and `W = ∇F` are
square integrable on the slab in fibre norm, then at a.e. time the slice of
`F` lies in the closed graph space of the leaf and its graph derivative is
the slice of `W`. One conull set of times serves every orthonormal frame.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X slab time openSlab)
open Sharp.Frame
open Heat.Plane (Comparable)
open LeafSlices (InGraph Square)

variable {K T : ℝ} {p q : ℕ}

/-- `st:fm095-1:leaf-slices`. -/
theorem leaf_slices (hT : 0 < T) {P : ℝ → Comparable K}
    (hP : ContDiffOn ℝ ∞ (fun z : Base => (P z.1).g z.2) (strip T))
    {F : SlabField p q} {W : SlabField p (q+1)} (hF : Square T P F) (hW : Square T P W)
    (hw : WeakSpace T P F W) :
    ∀ᵐ t ∂time T, ∀ (M : ℝ≥0∞) (L : Leaf K M), L.P = P t →
      InGraph L (fun x => F (t,x)) (fun x => W (t,x)) := by
  have hf := LeafSlices.square_iff.mp hF
  have hr := LeafSlices.rows_square hW
  have hc := LeafSlices.cut_slices (LeafSlices.path_matrix hT hP p q) hf hr
    (LeafSlices.space_lists hw)
  filter_upwards [hc,LeafSlices.slab_leaf_mem hf,
    ae_all_iff.mpr fun i => LeafSlices.slab_leaf_mem (hr i)] with t ht h₀ h₁ M L hL
  refine LeafSlices.single L h₀ h₁ ?_
  rw [hL]
  exact ht

/-- The assertion in the leaf graph of (N2), constructed from the metric alone. -/
theorem metric_slices (hT : 0 < T) {P : ℝ → Comparable K}
    (hP : ContDiffOn ℝ ∞ (fun z : Base => (P z.1).g z.2) (strip T))
    {F : SlabField p q} {W : SlabField p (q+1)} (hF : Square T P F) (hW : Square T P W)
    (hw : WeakSpace T P F W) :
    ∀ᵐ t ∂time T, InGraph (metricLeaf (P t)) (fun x => F (t,x)) (fun x => W (t,x)) :=
  (leaf_slices hT hP hF hW hw).mono fun t h => h ⊤ (metricLeaf (P t)) rfl

namespace Geometry

variable (A : Geometry K T)

/-- Square integrable entries in the parallel frame give the hypothesis of the slicing. -/
theorem square_entries {F : SlabField p q} (hF : MemLp (A.entries F) 2 (slab T)) :
    Square T A.P F := by
  have hl := A.local_of_entries hF
  refine ⟨fun I J => ?_,?_⟩
  · rw [Sharp.slab_open]
    exact (hl I J).aestronglyMeasurable
  · refine (eLpNorm_congr_norm_ae ?_).trans_lt hF.2
    filter_upwards [LeafSlices.strip_ae (T := T)] with z hz
    exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans
      ((A.leaf z.1 hz.1).length_eq z.2 (F z))

/-- The slices of a field with finite bulk norms, in the parallel frame. -/
theorem bulk_slices {F : SlabField p q} (u : A.Bulk F) :
    ∀ᵐ t ∂Sharp.time T, ∀ ht : t ∈ Icc 0 T,
      InGraph (A.leaf t ht) (fun x => F (t,x)) (fun x => u.dx (t,x)) :=
  (leaf_slices A.time.1 A.metric (A.square_entries u.value_mem) (A.square_entries u.space_mem)
    u.space_weak).mono fun t h ht => h _ (A.leaf t ht) rfl

end Geometry

end Curvature.Optical.Planar
