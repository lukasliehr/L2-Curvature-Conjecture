import Curvature.Extension.Classical.Maps
import Curvature.Extension.Classical.SeedNorm
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Seed, correction and source Hilbert spaces

Definition 42.2(2), `st:classical-extension:coupled`. The two top-level
pairs have the Hilbert product norm of ordered derivative classes.
The correction is the entire closed kernel of the trace in the second
slot. The input pair of a correction and a seed has the sum norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

abbrev P := Pair (A Sym) (T Sym)
abbrev Y := Pair (Z ℝ) (Z X)

def traceSym : Sym →L[ℝ] ℝ := trace.comp Sym.subtypeL

def traceMap : P →L[ℝ] T ℝ :=
  (mapField (orderedLayout 1) (-3/2) traceSym).comp (WithLp.sndL 2 ℝ (A Sym) (T Sym))

theorem traceMap_repr (u : P) :
    (traceMap u).repr =ᵐ[vol ⊤] fun x => (entries (u.snd.repr x).val).trace := by
  refine (mapField_repr traceSym u.snd).trans (.of_forall fun x => ?_)
  exact trace_apply _

def correctionSpace : Submodule ℝ P := traceMap.ker

abbrev Correction := ↥correctionSpace

abbrev Input := WithLp 1 (Correction × P)

/-- Fix the same inherited inner product for both nested symmetric subspaces. -/
private abbrev spaceInner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {t : ℕ} {ι : Type} [Fintype ι] {L : Layout t ι} {ν : ℝ} :
    InnerProductSpace ℝ (Space L F ν) := inferInstance
instance aSymInner : InnerProductSpace ℝ (A Sym) :=
  spaceInner (L := orderedLayout 2) (F := Sym) (ν := -1/2)
instance tSymInner : InnerProductSpace ℝ (T Sym) :=
  spaceInner (L := orderedLayout 1) (F := Sym) (ν := -3/2)
instance xInner : InnerProductSpace ℝ Correction :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := P) correctionSpace

theorem correction_closed : IsClosed (correctionSpace : Set P) := traceMap.isClosed_ker

instance correction_complete : CompleteSpace Correction :=
  correction_closed.isComplete.completeSpace_coe

theorem mem_correctionSpace (u : P) :
    u ∈ correctionSpace ↔ ∀ᵐ x ∂vol ⊤, (entries (u.snd.repr x).val).trace = 0 := by
  change traceMap u = 0 ↔ _
  constructor
  · intro h
    exact (traceMap_repr u).symm.trans (h.symm ▸ (Space.repr_zero (L := orderedLayout 1)
      (ν := -3/2) (E := ℝ)))
  · intro h
    exact Space.ext ((traceMap_repr u).trans ((show (fun x => (entries (u.snd.repr x).val).trace) =ᵐ[vol ⊤] 0 from h).trans Space.repr_zero.symm))

theorem Correction.trace_zero (z : Correction) :
    ∀ᵐ x ∂vol ⊤, (entries (z.val.snd.repr x).val).trace = 0 :=
  (mem_correctionSpace z.val).mp z.property

theorem Correction.trace_free (z : Correction) : ∀ᵐ x ∂vol ⊤, (z.val.snd.repr x).val ∈ Sym0 := by
  filter_upwards [z.trace_zero] with x hx
  exact (mem_Sym0 _).mpr ⟨(mem_Sym _).mp (z.val.snd.repr x).property, hx⟩

theorem input_norm (u : Input) : ‖u‖ = ‖u.fst‖ + ‖u.snd‖ :=
  WithLp.prod_norm_eq_of_L1 u

theorem pair_hilbert :
    Nonempty (InnerProductSpace ℝ P) ∧ CompleteSpace P ∧
    Nonempty (InnerProductSpace ℝ Y) ∧ CompleteSpace Y ∧
    Nonempty (InnerProductSpace ℝ Correction) ∧ CompleteSpace Correction ∧
    CompleteSpace Input :=
  ⟨⟨inferInstance⟩, inferInstance, ⟨inferInstance⟩, inferInstance, ⟨inferInstance⟩,
    inferInstance, inferInstance⟩

theorem pair_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (u : Pair E F) :
    ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal ‖u.fst‖ ^ 2 + ENNReal.ofReal ‖u.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]

theorem norm_P (u : P) : ENNReal.ofReal ‖u‖ = pNorm u.fst.repr u.snd.repr := by
  rw [pNorm, ← Ordered.norm_eq, ← Ordered.norm_eq, ← pair_sq,
    ENNReal.ofReal_pow (norm_nonneg _), one_div, ← ENNReal.rpow_two,
    ENNReal.rpow_rpow_inv two_ne_zero]
  rfl

theorem norm_Y (u : Y) : ENNReal.ofReal (‖u‖ ^ 2) =
    orderedNorm ⊤ 0 (-5/2) u.fst.repr ^ 2 + orderedNorm ⊤ 0 (-5/2) u.snd.repr ^ 2 := by
  rw [pair_sq, Ordered.norm_eq, Ordered.norm_eq]

theorem norm_Correction (z : Correction) :
    ENNReal.ofReal ‖z‖ = pNorm z.val.fst.repr z.val.snd.repr := norm_P _

def zPlusNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : X → F) : ℝ≥0∞ :=
  eLpNorm u 1 volume + eLpNorm (fun x => p x ^ (3 / 2 : ℝ) • u x) 2 volume

def MemZPlus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : X → F) : Prop :=
  AEStronglyMeasurable u volume ∧ zPlusNorm u < ⊤

end Curvature.Extension.Classical
