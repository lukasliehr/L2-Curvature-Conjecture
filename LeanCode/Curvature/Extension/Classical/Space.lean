import Curvature.Extension.Classical.Graph
import Curvature.Extension.Classical.Pairing

/-!
# Classes, representatives and the two exact Hilbert norms

Definition 42.2, `st:classical-extension:coupled`. Admissible functions
are the same for the ordered and Cartesian Hilbert sums. In both cases the
representative is read from the original weighted graph, so all of its
distributional derivatives are determined a.e.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι} {f : X → E}

def changeLayout (L : Layout s ι) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ν : ℝ) : Hs ℝ E ⊤ s ν ≃ₗ[ℝ] Space L E ν :=
  LinearEquiv.ofInjective (jetLinear L E ν) (jetMap_antilipschitz L E ν).injective

def Space.repr (u : Space L E ν) : X → E :=
  Hs.repr ((changeLayout L E ν).symm u)

theorem Space.mem (u : Space L E ν) : Mem ⊤ s ν u.repr := mem_iff.mpr (Hs.mem _)

theorem Space.entry_ae (u : Space L E ν) (i : ι) :
    ⇑(u.val i) =ᵐ[vol ⊤] term ⊤ ν (L.idx i).val u.repr := by
  obtain ⟨v, rfl⟩ := (changeLayout L E ν).surjective u
  rw [repr, LinearEquiv.symm_apply_apply]
  exact jet_ae L v i

theorem Space.ext {u v : Space L E ν} (he : u.repr =ᵐ[vol ⊤] v.repr) : u = v :=
  (changeLayout L E ν).symm.injective (Hs.ext he)

theorem Space.repr_add (u v : Space L E ν) :
    (u + v).repr =ᵐ[vol ⊤] u.repr + v.repr := by
  rw [repr, map_add]
  exact Hs.repr_add _ _

theorem Space.repr_smul (c : ℝ) (u : Space L E ν) :
    (c • u).repr =ᵐ[vol ⊤] c • u.repr := by
  rw [repr, map_smul]
  exact Hs.repr_smul _ _

theorem Space.repr_zero : (0 : Space L E ν).repr =ᵐ[vol ⊤] 0 := by
  simpa only [zero_smul] using repr_smul 0 (0 : Space L E ν)

/-- The norm uses each selected slot once, preserving all repetitions. -/
theorem Space.norm_sq (u : Space L E ν) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∑ i, termNorm ⊤ ν (L.idx i).val u.repr ^ 2 := by
  change ENNReal.ofReal (‖u.val‖ ^ 2) = _
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [termNorm, ← eLpNorm_congr_ae (u.entry_ae i), ENNReal.ofReal_pow (norm_nonneg _),
    Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

theorem Space.norm_eq (u : Space L E ν) :
    ENNReal.ofReal ‖u‖ = (∑ i, termNorm ⊤ ν (L.idx i).val u.repr ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Space.norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_rpow_inv two_ne_zero]

theorem Cartesian.norm_eq (u : Cartesian E s ν) : ENNReal.ofReal ‖u‖ = multiNorm ⊤ s ν u.repr :=
  Space.norm_eq u

theorem Ordered.norm_eq (u : Ordered E s ν) : ENNReal.ofReal ‖u‖ = orderedNorm ⊤ s ν u.repr :=
  Space.norm_eq u

theorem Ordered.inner_eq (u v : Ordered E s ν) :
    ⟪u, v⟫ = orderedPairing ⊤ s ν u.repr v.repr := by
  change ⟪u.val, v.val⟫ = _
  rw [PiLp.inner_apply, orderedPairing_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.entry_ae i, v.entry_ae i] with x hx hy
  rw [hx, hy]
  rfl

def Mem.toSpace (L : Layout s ι) (hf : Mem ⊤ s ν f) : Space L E ν :=
  changeLayout L E ν ((mem_iff.mp hf).toHs ℝ)

theorem Mem.repr_toSpace (L : Layout s ι) (hf : Mem ⊤ s ν f) :
    (hf.toSpace L).repr =ᵐ[vol ⊤] f := by
  rw [Space.repr, toSpace, LinearEquiv.symm_apply_apply]
  exact (mem_iff.mp hf).repr_toHs ℝ

theorem Mem.ordered_norm (hf : Mem ⊤ s ν f) :
    ENNReal.ofReal ‖hf.toSpace (orderedLayout s)‖ = orderedNorm ⊤ s ν f :=
  (Ordered.norm_eq _).trans (norms_congr (Space.mem _).1 (hf.repr_toSpace _) ν).2.2

theorem Mem.cartesian_norm (hf : Mem ⊤ s ν f) :
    ENNReal.ofReal ‖hf.toSpace (multiLayout s)‖ = multiNorm ⊤ s ν f :=
  (Cartesian.norm_eq _).trans (norms_congr (Space.mem _).1 (hf.repr_toSpace _) ν).1

theorem mem_iff_exists (L : Layout s ι) :
    Mem ⊤ s ν f ↔ ∃ u : Space L E ν, u.repr =ᵐ[vol ⊤] f :=
  ⟨fun h => ⟨h.toSpace L, h.repr_toSpace L⟩, fun ⟨u, h⟩ => u.mem.congr h⟩

abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :=
  Ordered E 2 (-1/2)

abbrev T (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :=
  Ordered E 1 (-3/2)

abbrev Z (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :=
  Ordered E 0 (-5/2)

theorem hilbert_both (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : ℕ) (ν : ℝ) :
    Nonempty (InnerProductSpace ℝ (Cartesian E s ν)) ∧ CompleteSpace (Cartesian E s ν) ∧
    Nonempty (InnerProductSpace ℝ (Ordered E s ν)) ∧ CompleteSpace (Ordered E s ν) :=
  ⟨⟨inferInstance⟩, inferInstance, ⟨inferInstance⟩, inferInstance⟩

end Curvature.Extension.Classical
