import Curvature.Einstein.Ricci.Boundary

/-!
# Reduced Ricci equation through both time faces

Lemma 27.12 (`st:einstein-a:ricci`). The time interval is allowed to be
closed, half-open, open or unbounded. Only positive length enters the
proof. A relatively open subdomain inherits unique differentiation
and density of the interior from the full slab.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein

theorem slab_convex (J : Time.Domain) : Convex ℝ (slab J) :=
  J.connected.convex.linear_preimage ((EuclideanSpace.proj 0 : X →L[ℝ] ℝ).toLinearMap)

theorem slab_interior_nonempty (J : Time.Domain) : (interior (slab J)).Nonempty := by
  obtain ⟨s,hs⟩ := J.interior_nonempty
  have hc : Continuous (fun x : X => x 0) := (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous
  exact ⟨point s 0,interior_maximal (preimage_mono (f := fun x : X => x 0) interior_subset)
    (isOpen_interior.preimage hc) hs⟩

theorem slab_uniqueDiff (J : Time.Domain) : UniqueDiffOn ℝ (slab J) :=
  uniqueDiffOn_convex (slab_convex J) (slab_interior_nonempty J)

theorem slab_closure (J : Time.Domain) : slab J ⊆ closure (interior (slab J)) := by
  rw [(slab_convex J).closure_interior_eq_closure_of_nonempty_interior (slab_interior_nonempty J)]
  exact subset_closure

theorem slab_relative_uniqueDiff (J : Time.Domain) {W : Set X} (ho : IsOpen W) :
    UniqueDiffOn ℝ (slab J ∩ W) :=
  (slab_uniqueDiff J).inter ho

theorem slab_relative_closure (J : Time.Domain) {W : Set X} (ho : IsOpen W) :
    slab J ∩ W ⊆ closure (interior (slab J ∩ W)) := by
  rw [interior_inter,ho.interior_eq]
  exact (inter_subset_inter_left _ (slab_closure J)).trans ho.closure_inter

/-- All three coordinate identities on a relatively open part of the
slab, with within-time derivatives at the included faces. -/
theorem ricci_slab (J : Time.Domain) {W : Set X} (ho : IsOpen W)
    {g : X → Sym 4} (hg : ContDiffOn ℝ ∞ g (slab J ∩ W))
    (hd : MapsTo g (slab J ∩ W) regular) :
    let D := slab J ∩ W
    (∀ x ∈ D, ∀ i j, ricciWithin D g x i j =
      (∑ k, fderivWithin ℝ (ΓWithin D g k i j) D x (Sobolev.axis k)) -
      (∑ k, fderivWithin ℝ (ΓWithin D g k i k) D x (Sobolev.axis j)) +
      (∑ k, ∑ a, ΓWithin D g k k a x * ΓWithin D g a i j x) -
      (∑ k, ∑ a, ΓWithin D g k j a x * ΓWithin D g a i k x)) ∧
    (∀ x ∈ D, ∀ i j, ricciWithin D g x i j =
      -(1/2:ℝ) * waveWithin D g x i j +
      (1/2:ℝ) * (fderivWithin ℝ (CWithin D g j) D x (Sobolev.axis i) +
        fderivWithin ℝ (CWithin D g i) D x (Sobolev.axis j)) +
      (P (g x) (jetWithin D g x)).val i j) ∧
    ((∀ x ∈ D, reducedWithinAt D g x) ↔ Equation D reducedSource g) := by
  have hu := slab_relative_uniqueDiff J ho
  have hc := slab_relative_closure J ho
  exact ⟨fun _ => ricci_connectionWithin hu hc hg hd,fun _ => ricci_expansionWithin hu hc hg hd,
    reduced_equationWithin_iff hu hc hg hd⟩

end Curvature.Einstein
