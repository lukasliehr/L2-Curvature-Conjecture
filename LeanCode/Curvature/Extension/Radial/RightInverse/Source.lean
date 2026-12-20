import Curvature.Extension.Classical.Space
import Curvature.Weighted.WeakCalculus.Product

/-!
# The source class of the radial inverses

At order zero the exact ordered norm is the single L² norm of `p • f`.
This identifies the weighted source of `sc:ce-radial:first-order` with
the source space used in the coupled constraint system.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Radial

open Weighted Classical

theorem volume_top : vol ⊤ = volume := by rw [vol, Opens.coe_top, Measure.restrict_univ]

section Source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}

theorem source_multiNorm (f : X → E) :
    multiNorm ⊤ 0 (-5/2) f = eLpNorm (fun x => p x • f x) 2 volume := by
  have he : multiSq ⊤ 0 (-5/2) f = eLpNorm (fun x => p x • f x) 2 volume ^ 2 := by
    rw [multiSq, Finset.sum_eq_single (zeroIndex 0)]
    · rw [termNorm, volume_top]
      unfold term
      simp
    · exact fun a _ ha => (ha (jetIndex_zero a)).elim
    · simp
  rw [multiNorm, he, ← ENNReal.rpow_two, one_div, ENNReal.rpow_rpow_inv two_ne_zero]

theorem source_orderedNorm (f : X → E) :
    orderedNorm ⊤ 0 (-5/2) f = eLpNorm (fun x => p x • f x) 2 volume := by
  obtain ⟨hl, hu⟩ := ordered_comparison ⊤ 0 (-5/2) f
  rw [← source_multiNorm]
  exact le_antisymm (by simpa using hu) hl

theorem memZ_iff :
    Mem ⊤ 0 (-5/2) f ↔ MemLp (fun x => p x • f x) 2 volume := by
  rw [Mem, localSobolev_zero, source_multiNorm]
  constructor
  · rintro ⟨hf, hm⟩
    exact ⟨p_continuous.aestronglyMeasurable.smul
      (volume_top ▸ hf.aestronglyMeasurable), hm⟩
  intro hm
  have hl : LocalL2 ⊤ (fun x => p x • f x) := fun K _ _ => hm.restrict K
  refine ⟨?_, hm.2⟩
  have h := hl.smul_continuous (p_continuous.inv₀ (fun x => (p_pos x).ne')).continuousOn
  exact h.congr (.of_forall fun x => inv_smul_smul₀ (p_pos x).ne' (f x))

end Source

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem zNorm (u : Z E) :
    ENNReal.ofReal ‖u‖ = eLpNorm (fun x => p x • u.repr x) 2 volume :=
  (Ordered.norm_eq u).trans (source_orderedNorm u.repr)

theorem zMem (u : Z E) : MemLp (fun x => p x • u.repr x) 2 volume :=
  memZ_iff.mp u.mem

theorem zRepr_measurable (u : Z E) : AEStronglyMeasurable u.repr volume := by
  rw [← volume_top]
  exact u.mem.1.localL2.aestronglyMeasurable

def source {f : X → E} (hf : MemLp (fun x => p x • f x) 2 volume) : Z E :=
  (memZ_iff.mpr hf).toSpace (orderedLayout 0)

theorem source_repr {f : X → E} (hf : MemLp (fun x => p x • f x) 2 volume) :
    (source hf).repr =ᵐ[volume] f := by
  exact volume_top ▸ (memZ_iff.mpr hf).repr_toSpace (orderedLayout 0)

theorem source_norm {f : X → E} (hf : MemLp (fun x => p x • f x) 2 volume) :
    ENNReal.ofReal ‖source hf‖ = eLpNorm (fun x => p x • f x) 2 volume :=
  (memZ_iff.mpr hf).ordered_norm.trans (source_orderedNorm f)

end Curvature.Extension.Radial
