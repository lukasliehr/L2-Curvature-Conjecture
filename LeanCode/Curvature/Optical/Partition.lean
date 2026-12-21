import Curvature.Optical.Partition.Equiv
import Curvature.Optical.Partition.Bilinear

/-!
# Labelled derivatives of a composition and a bilinear map

Lemma 29.8 (`st:fm031-1:partition-derivatives`). The outer
derivative has the blocks as labels, and each inner derivative
has the individual labels of its block. The equality is over
actual partitions of the given finite set. The only partition
of the empty set has no blocks.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.Partition

variable {ι E F G : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {W : Set F} {Z : E → F} {P : F → G} {x : E}

theorem composition (ho : IsOpen U) (hw : IsOpen W)
    (hz : ContDiffOn ℝ ∞ Z U) (hp : ContDiffOn ℝ ∞ P W)
    (hm : MapsTo Z U W) (hx : x ∈ U) (I : Finset ι) (v : ι → E) :
    D I v (P ∘ Z) x =
      ∑ π : Finpartition I, D π.parts (fun B => D B v Z x) P (Z x) := by
  rw [D_enum ho (hp.comp hz hm) hx I v (label I) (injective_label I) (mem_label I),
    Calculus.composition_on ho hw hp hz hm hx]
  refine Fintype.sum_equiv (equiv I) _ _ fun π => ?_
  change _ = D (forget I π).parts _ _ _
  rw [D_enum hw hp (hm hx) _ _ (block I π) (injective_block I π) (mem_parts I π)]
  apply congrArg
  funext i
  exact (D_enum ho hz hx _ v (label I ∘ π.emb i)
    ((injective_label I).comp (π.emb_strictMono i).injective) (fun a => mem_block I π a i)).symm

theorem empty_partition (π : Finpartition (∅ : Finset ι)) : π.parts = ∅ :=
  π.parts_eq_empty_iff.mpr rfl

theorem empty_value (P : F → G) (Z : E → F) (x : E) (v : ι → E) :
    (∑ π : Finpartition (∅ : Finset ι), D π.parts (fun B => D B v Z x) P (Z x)) = P (Z x) := by
  haveI : Unique (Finpartition (∅ : Finset ι)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset ι)))
  rw [Fintype.sum_unique,empty_partition,D_empty]

end Curvature.Optical.Partition
