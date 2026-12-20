import Curvature.Einstein.Matrix
import Curvature.Geometry.LocalInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local coordinate inversion and smooth cutoffs

Lemma 27.5 (`st:fm029-1:calculus-bridges`), parts (4) and (6).
The first component of the local inverse preserves time. The cutoff is
constructed on the ambient space with its closed support inside the
prescribed open set.
-/

open Filter Set
open scoped ContDiff Manifold Topology

namespace Curvature.Einstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The augmented map has injective differential as soon as the partial
differential in the spatial coordinates is injective. -/
theorem augmented_injective {y : ℝ × E → E} {p : ℝ × E} (hy : DifferentiableAt ℝ y p)
    (hinj : Function.Injective (fderiv ℝ (fun x => y (p.1, x)) p.2)) :
    Function.Injective (fderiv ℝ (fun z => (z.1, y z)) p) := by
  have hv : HasFDerivAt (fun x => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have he : fderiv ℝ (fun x => y (p.1, x)) p.2 =
      (fderiv ℝ y p).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hy.hasFDerivAt.comp p.2 hv).fderiv
  rw [he] at hinj
  rw [(hasFDerivAt_fst.prodMk hy.hasFDerivAt).fderiv]
  rintro ⟨s, x⟩ ⟨t, w⟩ h
  have hst : s = t := congrArg Prod.fst h
  subst t
  have heq : fderiv ℝ y p (s, x) = fderiv ℝ y p (s, w) := congrArg Prod.snd h
  have hx : (s, x) = (s, (0 : E)) + (0, x) := by simp
  have hw : (s, w) = (s, (0 : E)) + (0, w) := by simp
  rw [hx, hw, map_add, map_add] at heq
  exact Prod.ext rfl (hinj (add_left_cancel heq))

/-- The local inverse uses the same first coordinate on its entire open target. -/
theorem augmented_inverse {y : ℝ × E → E} {O : Set (ℝ × E)} {k : ℕ∞ω} {p : ℝ × E}
    (ho : IsOpen O) (hp : p ∈ O) (hy : ContDiffOn ℝ k y O) (hk : 1 ≤ k)
    (hinj : Function.Injective (fderiv ℝ (fun x => y (p.1, x)) p.2)) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
      ⇑e = (fun z => (z.1, y z)) ∧ p ∈ e.source ∧ e.source ⊆ O ∧
      ContDiffOn ℝ k e e.source ∧ ContDiffOn ℝ k e.symm e.target ∧
      ∀ z ∈ e.target, (e.symm z).1 = z.1 := by
  have hd := (hy.contDiffAt (ho.mem_nhds hp)).differentiableAt
    (ENat.one_le_iff_ne_zero_withTop.mp hk)
  obtain ⟨e, he, hp', hs, hf, hg⟩ := smoothLocalInverse_of_injective ho hp
    (contDiff_fst.contDiffOn.prodMk hy) hk (augmented_injective hd hinj)
  refine ⟨e, he, hp', hs, hf, hg, fun z hz => ?_⟩
  have h := congrArg Prod.fst (e.right_inv hz)
  rwa [he] at h

/-- A smooth cutoff with support compactly contained in the open set.
This includes the empty compact set. -/
theorem compact_cutoff {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hs : K ⊆ V) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ V ∧ ∀ x ∉ V, χ x = 0 := by
  obtain ⟨L, hl, hkl, hlv⟩ := exists_compact_between hK hV hs
  obtain ⟨f, hone, hzero, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, E) (n := ⊤) hK.isClosed hkl
  have ht : tsupport f ⊆ L := closure_minimal
    (Function.support_subset_iff'.mpr hzero) hl.isClosed
  exact ⟨f, f.contMDiff.contDiff, hf, hone, hl.of_isClosed_subset (isClosed_tsupport f) ht,
    ht.trans hlv, fun x hx => hzero x (fun h => hx (hlv h))⟩

end Curvature.Einstein
